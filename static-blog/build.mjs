// Run in the frontend project. All content and publication decisions come from Lean.
import { execFileSync } from 'node:child_process'
import fs from 'node:fs'
import { createRequire } from 'node:module'
import path from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const root = fileURLToPath(new URL('../', import.meta.url))
const require = createRequire(path.resolve('package.json'))
const { parseFragment, serialize } = require('parse5')
const katex = require('katex')
const hljs = require('highlight.js')
hljs.registerLanguage('lean', require('highlightjs-lean'))

const source = path.resolve(process.env.PUDDING_POSTS || 'src/posts/md')
const output = process.argv.includes('--cup-preview') ? '_cup-preview' :
  process.argv.includes('--drafts') ? '_preview' : '_site'
const flags = process.argv.includes('--drafts') ? ['--drafts'] : []
if (!process.argv.includes('--watch')) {
  execFileSync('lake', ['build', 'pudding-blog'], { cwd: root, stdio: ['ignore', 2, 2] })
}
const executable = path.join(root, '.lake/build/bin/pudding-blog')
if (process.argv.includes('--api')) {
  execFileSync(executable, [source, '--api', ...flags], { stdio: 'inherit' })
  process.exit(0)
}
const posts = JSON.parse(execFileSync(executable,
  [source, ...flags], { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }))

// Keep typesetting and highlighting out of the browser bundle.
function enhance(node, images) {
  const attr = name => node.attrs?.find(a => a.name === name)
  const classes = attr('class')?.value.split(' ') || []
  const text = node.childNodes?.map(c => c.value || '').join('')
  if (node.tagName === 'span' && classes.includes('math')) {
    const tex = (attr('data-macros')?.value || '') + text
    const html = katex.renderToString(tex, { displayMode: classes.includes('display'), throwOnError: false })
    node.childNodes = parseFragment(html).childNodes
    return
  }
  if (node.tagName === 'code' && classes[0]?.startsWith('language-')) {
    const language = classes[0].slice(9)
    if (hljs.getLanguage(language)) {
      node.childNodes = parseFragment(hljs.highlight(text, { language }).value).childNodes
      attr('class').value += ' hljs'
    }
  }
  if (node.tagName === 'img') {
    const src = attr('src')
    if (src) src.value = images(src.value)
  }
  for (const child of node.childNodes || []) enhance(child, images)
}

const stage = fs.mkdtempSync(path.resolve('.pudding-build-'))
fs.chmodSync(stage, 0o755)
const assets = path.join(stage, 'assets')
process.on('exit', () => fs.rmSync(stage, { recursive: true, force: true }))
fs.cpSync('public', stage, { recursive: true, filter: f => f !== 'public/post-images' })
fs.mkdirSync(assets, { recursive: true })
const media = path.join(stage, 'post-images')
for (const post of posts) {
  const dir = path.join(source, post.slug)
  const files = new Set()
  if (fs.existsSync(path.join(dir, 'index.md'))) {
    for (const file of fs.readdirSync(dir, { withFileTypes: true })) {
      if (!file.isFile() || !/\.(png|jpe?g|gif|svg|webp|mp4|webm|ogg|mp3|wav)$/i.test(file.name)) continue
      const dest = path.join(media, post.slug, file.name)
      fs.mkdirSync(path.dirname(dest), { recursive: true })
      fs.copyFileSync(path.join(dir, file.name), dest)
      files.add(file.name)
    }
  }
  const resolve = url => {
    const name = url.replace(/^\.\//, '')
    return files.has(name) ? '/post-images/' + post.slug + '/' + name : url
  }
  post.meta.image = resolve(post.meta.image)
  const fragment = parseFragment(post.html)
  enhance(fragment, resolve)
  post.html = serialize(fragment)
}
const config = JSON.parse(fs.readFileSync('site/site.json'))
const dates = new Intl.DateTimeFormat('en-US', { year: 'numeric', month: 'long', day: 'numeric', timeZone: 'UTC' })
const timestamp = post => Date.parse(post.meta.date) || 0
const cards = posts.sort((a, b) => timestamp(b) - timestamp(a)).map(({ slug, meta, excerpt, html }) => {
  const date = new Date(meta.date)
  const summary = meta.summary || excerpt
  return {
    slug, title: meta.title, draft: meta.draft, image: meta.image, description: meta.summary,
    date: Number.isNaN(date.getTime()) ? '' : dates.format(date),
    excerpt: summary.slice(0, config.excerptLength), html,
  }
})
execFileSync(executable, ['--layout', 'site', stage, flags.length ? 'dev' : 'production'],
  { input: JSON.stringify(cards), stdio: ['pipe', 'inherit', 'inherit'] })

const css = await require('postcss')([
  require('tailwindcss')(require('./tailwind.config.cjs')), require('autoprefixer'),
]).process(fs.readFileSync('src/globals.css', 'utf8'), { from: 'src/globals.css' })
const shared = path.join(root, 'static-blog')
const vendor = path.join(root, 'core/editor')
const katexDist = path.dirname(require.resolve('katex/dist/katex.min.css'))
const read = file => fs.readFileSync(file, 'utf8')
fs.writeFileSync(path.join(assets, 'site.css'), [
  read('src/App.css'), css.css, read(path.join(shared, 'site.css')),
  read(require.resolve('highlight.js/styles/github-dark.css')), read(path.join(katexDist, 'katex.min.css')),
].join('\n'))
fs.cpSync(path.join(katexDist, 'fonts'), path.join(assets, 'fonts'), { recursive: true })
fs.copyFileSync(path.join(shared, 'site.js'), path.join(assets, 'site.js'))
fs.copyFileSync('site/background.js', path.join(assets, 'background.js'))
if (fs.existsSync('site/build.mjs')) {
  const site = await import(pathToFileURL(path.resolve('site/build.mjs')))
  await site.buildExtras(stage)
}
// Reuse the CMS's chart and Penrose renderers only on pages with such blocks.
for (const card of cards) {
  if (!/<figure class="(chart|penrose)"/.test(card.html)) continue
  for (const script of ['charts.js', 'page.js', 'vendor/penrose.js'])
    fs.copyFileSync(path.join(vendor, script), path.join(assets, path.basename(script)))
  const page = path.join(stage, 'blog', card.slug, 'index.html')
  fs.writeFileSync(page, read(page).replace('</head>',
    '<script defer src="/assets/charts.js"></script><script type="module" src="/assets/page.js"></script></head>'))
}
fs.rmSync(output, { recursive: true, force: true })
fs.renameSync(stage, output)
console.log(`Pudding rendered ${posts.length} posts into ${output}`)
