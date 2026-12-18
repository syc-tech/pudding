import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { createServer as httpServer } from 'node:http'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const binary = fileURLToPath(new URL('../.lake/build/bin/pudding-blog', import.meta.url))
const posts = resolve(process.env.PUDDING_POSTS || 'src/posts/md')
const host = '127.0.0.1'

// Keep the write API on a separate origin from site scripts and authored HTML.
export function editor(preview, status) {
  const assets = new Map([['/', 'cms.html'], ['/cms.js', 'cms.js'], ['/cms.css', 'cms.css']])
  const server = httpServer(async (req, res) => {
    const authority = host + ':' + server.address().port
    res.setHeader('Cache-Control', 'no-store')
    res.setHeader('X-Frame-Options', 'DENY')
    res.setHeader('X-Content-Type-Options', 'nosniff')
    const reply = (code, value, type = 'application/json') => {
      res.writeHead(code, { 'Content-Type': type + '; charset=utf-8' })
      res.end(type === 'application/json' ? JSON.stringify(value) : value)
    }
    if (req.headers.host !== authority) return reply(403, 'Invalid host')
    const asset = assets.get(req.url)
    if (req.method === 'GET' && asset) {
      const type = asset === 'cms.js' ? 'text/javascript' : asset === 'cms.css' ? 'text/css' : 'text/html'
      return reply(200, readFileSync(new URL(asset, import.meta.url)), type)
    }
    if (req.method !== 'POST' || req.headers.origin !== 'http://' + authority ||
        req.headers['content-type'] !== 'application/json') return reply(403, 'Invalid origin or request')
    try {
      let size = 0
      const chunks = []
      for await (const chunk of req) {
        size += chunk.length
        if (size > 8 * 1024 * 1024) return reply(413, 'Post is too large')
        chunks.push(chunk)
      }
      const run = (...args) => execFileSync(binary, args, {
        encoding: 'utf8', input: Buffer.concat(chunks), stdio: 'pipe', maxBuffer: 64 * 1024 * 1024,
      })
      switch (req.url) {
        case '/status': return reply(200, status)
        case '/documents': return reply(200, { preview, documents: JSON.parse(run('--documents', posts)) })
        case '/preview': return reply(200, JSON.parse(run('--preview')))
        case '/save':
          run('--save', posts)
          return reply(200, true)
        default: return reply(404, 'Unknown action')
      }
    } catch (error) {
      reply(400, String(error.stderr || error.message).trim())
    }
  })
  return server
}

export async function serve(createServer) {
  const status = { generation: 0, error: '' }
  const build = (...extra) => {
    try {
      execFileSync(process.execPath, ['scripts/site.js', '--drafts', ...extra], { stdio: 'inherit' })
      status.generation++
      status.error = ''
      return true
    } catch {
      status.error = 'Build failed. See the terminal. The site still shows the last successful build.'
      return false
    }
  }
  build()
  const server = await createServer({ root: '_preview', configFile: false, appType: 'mpa',
    publicDir: false, server: { host, cors: false, fs: { allow: [resolve('_preview')] },
      watch: { usePolling: process.platform === 'darwin', interval: 500, ignored: ['**/.pudding-build-*/**', '**/*.pudding.index*', '**/*.writing'] } } })
  watchSources(server.watcher, () => {
    if (build('--watch')) server.ws.send({ type: 'full-reload' })
  })
  await server.listen()
  server.printUrls()
  const cms = editor(server.resolvedUrls.local[0], status)
  cms.listen(Number(process.env.PUDDING_PORT || 0), host, () =>
    console.log('Pudding CMS  http://' + host + ':' + cms.address().port + '/'))
  server.httpServer.on('close', () => cms.close())
  return server
}

export function watchSources(watcher, rebuild) {
  const sources = ['site', 'src', 'public', 'tailwind.config.cjs', posts].map(p => resolve(p))
  const cups = process.env.PUDDING_CUP_SOURCE
  if (cups && !cups.startsWith('https://')) sources.push(resolve(cups))
  let timer
  watcher.add(sources)
  watcher.on('all', (_, file) => {
    if (!sources.some(source => file === source || file.startsWith(source + '/'))) return
    clearTimeout(timer)
    timer = setTimeout(rebuild, 250)
  })
}
