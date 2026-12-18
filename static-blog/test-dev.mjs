// Run with node --test static-blog/test-dev.mjs after lake build pudding-blog.
import test from 'node:test'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { Readable } from 'node:stream'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

test('local editor, both storage paths and static query', async t => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'pudding-test-'))
  t.after(() => fs.rmSync(dir, { recursive: true }))
  process.env.PUDDING_POSTS = dir
  const { editor } = await import('./dev.mjs')
  const server = editor('http://127.0.0.1:5173/', { generation: 1 })
  server.address = () => ({ port: 8080 })
  const send = (url, data, origin = 'http://127.0.0.1:8080', expected = 200) =>
    new Promise((resolve, reject) => {
      const req = Object.assign(Readable.from([Buffer.from(JSON.stringify(data || {}))]), {
        url, method: 'POST', headers: { host: '127.0.0.1:8080', origin, 'content-type': 'application/json' },
      })
      const res = {
        setHeader() {}, writeHead(code) { this.status = code },
        end(body) {
          if (this.status !== expected) reject(Error(this.status + ' ' + body))
          else resolve(JSON.parse(body))
        },
      }
      server.emit('request', req, res)
    })
  const binary = fileURLToPath(new URL('../.lake/build/bin/pudding-blog', import.meta.url))
  const build = (...args) => JSON.parse(execFileSync(binary, [dir, ...args]))
  const post = { slug: 'sample', title: 'A test', draft: true, date: '2026-12-18',
    image: '', summary: '', content: 'A **draft**.' }
  const save = (next, previous = null) => send('/save', { previous, next })
  const file = { storage: 'markdown', post }
  await send('/save', { previous: null, next: file }, 'http://127.0.0.1:5173', 403)
  assert.match((await send('/preview', post)).html, /<strong>draft/)
  assert.deepEqual(fs.readdirSync(dir), [])
  await save(file)
  assert.deepEqual(fs.readdirSync(dir), ['sample.md'])
  const source = path.join(dir, 'sample.md')
  fs.writeFileSync(source, fs.readFileSync(source, 'utf8').replace('title:', 'other: preserved\ntitle:'))
  const published = { storage: 'markdown', post: { ...post, title: 'Revised', draft: false } }
  await save(published, file)
  assert.match(fs.readFileSync(source, 'utf8'), /other: preserved/)
  await send('/save', { next: file, previous: file }, undefined, 400)
  const db = { storage: 'database', post: { ...post, slug: 'entry' } }
  await save(db)
  assert.equal(build().length, 1)
  assert.equal(build('--drafts').length, 2)
  const updated = { storage: 'database', post: { ...db.post, draft: false, content: 'Revised' } }
  await save(updated, db)
  assert.deepEqual((await send('/documents')).documents, [published, updated])
  assert.equal(build('--api').pages.length, 2)
  assert.equal(build().find(p => p.slug === 'entry').html, '<p>Revised</p>')
  await send('/save', { next: { ...db, post }, previous: null }, undefined, 400)
})

test('local Cup notifications refresh an unchanged consumer on edit and withdrawal', async t => {
  const { EventEmitter, once } = await import('node:events')
  const { watchSources } = await import('./dev.mjs')
  const watcher = new EventEmitter()
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'pudding-cup-'))
  t.after(() => fs.rmSync(dir, { recursive: true }))
  const exports = path.join(dir, 'publisher')
  const consumer = path.join(dir, 'consumer')
  const gid = 'a'.repeat(64), mid = 'b'.repeat(64)
  fs.mkdirSync(path.join(exports, gid), { recursive: true })
  fs.mkdirSync(consumer)
  const file = path.join(exports, gid, mid + '.md')
  const source = '---\ntitle: Consumer\n---\n\n```cup\n' + gid + '/' + mid + '\n```\n'
  fs.writeFileSync(path.join(consumer, 'article.md'), source)
  process.env.PUDDING_CUP_SOURCE = exports
  watcher.add = paths => assert(paths.includes(exports))
  const binary = fileURLToPath(new URL('../.lake/build/bin/pudding-blog', import.meta.url))
  watchSources(watcher, () => {
    try {
      const pages = JSON.parse(execFileSync(binary, [consumer], { stdio: 'pipe' }))
      watcher.emit('result', pages[0].html)
    } catch (error) { watcher.emit('result', String(error.stderr)) }
  })
  for (const [kind, value] of [['add', 'First'], ['change', 'Updated'], ['unlink', null]]) {
    if (value) fs.writeFileSync(file, value)
    else fs.unlinkSync(file)
    watcher.emit('all', kind, file)
    const [result] = await once(watcher, 'result')
    if (value) assert.equal(result, '<blockquote><p>' + value + '</p></blockquote>')
    else assert.match(result, /missing Cup/)
  }
  assert.equal(fs.readFileSync(path.join(consumer, 'article.md'), 'utf8'), source)
})
