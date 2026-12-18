const $ = selector => document.querySelector(selector)
const form = $('form')
const fields = form.elements
let documents = [], selected = null, dirty = false, timer, version = 0, generation
async function request(action, data = {}) {
  const response = await fetch('/' + action, { method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(data) })
  const result = await response.json()
  if (!response.ok) throw Error(result)
  return result
}
function report(error) { $('#error').textContent = error.message }
function list() {
  $('nav').replaceChildren()
  $('#count').textContent = documents.length + ' posts'
  const term = $('#search').value.toLowerCase()
  for (const doc of documents) {
    const p = doc.post
    if (!(p.title + ' ' + p.slug).toLowerCase().includes(term)) continue
    const button = document.createElement('button')
    button.textContent = p.title || p.slug
    const note = document.createElement('small')
    note.textContent = [p.draft && 'Draft', p.date, doc.storage === 'database' && 'DB'].filter(Boolean).join(' · ')
    button.append(note)
    button.setAttribute('aria-current', String(doc === selected))
    button.onclick = () => select(doc)
    $('nav').append(button)
  }
}
function read() {
  const post = { draft: fields.draft.checked }
  for (const key of ['slug','title','date','summary','image','content']) post[key] = fields[key].value
  return { storage: fields.storage.value, post }
}
function preview() {
  clearTimeout(timer)
  const ticket = ++version
  timer = setTimeout(async () => {
    try {
      const post = read().post
      const { html } = await request('preview', { ...post, slug: post.slug || 'untitled' })
      if (ticket !== version) return
      const heading = document.createElement('h1')
      heading.className = 'text-3xl font-bold mb-4'
      heading.textContent = post.title
      const base = $('#site').href
      $('iframe').srcdoc = '<!doctype html><html class="dark"><base href="' + base + 'post-images/' +
        encodeURIComponent(post.slug) + '/"><link rel="stylesheet" href="' + base + 'assets/site.css?direct">' +
        '<main style="padding:6%">' + heading.outerHTML + '<article class="post-content leading-7">' + html + '</article></main>'
      $('#build').textContent = ''
    } catch (error) { if (ticket === version) $('#build').textContent = error.message }
  }, 280)
}
function select(doc) {
  if (dirty && !confirm('Discard unsaved edits?')) return
  selected = doc
  form.reset()
  if (doc) {
    for (const [key, value] of Object.entries(doc.post)) {
      if (key === 'draft') fields.draft.checked = value
      else fields[key].value = value
    }
    fields.storage.value = doc.storage
    $('#page').href = $('#site').href + 'blog/' + doc.post.slug + '/'
  } else {
    fields.draft.checked = true
    fields.date.value = new Date().toISOString().slice(0, 10)
    fields.title.focus()
  }
  fields.slug.disabled = fields.storage.disabled = Boolean(doc)
  $('#page').hidden = !doc
  $('#state').textContent = doc ? 'Saved' : 'New draft'
  $('#error').textContent = ''
  dirty = false
  list()
  preview()
}
$('#search').oninput = list
$('#new').onclick = () => select(null)
form.oninput = () => {
  dirty = true
  $('#state').textContent = 'Unsaved'
  preview()
}
form.onsubmit = async event => {
  event.preventDefault()
  const next = read(), previous = selected
  $('#save').disabled = true
  try {
    await request('save', { previous, next })
    documents = [next, ...documents.filter(doc => doc !== previous)]
    if (selected === previous) {
      selected = next
      if (JSON.stringify(read()) === JSON.stringify(next)) {
        dirty = false
        select(next)
      } else {
        fields.slug.disabled = fields.storage.disabled = true
      }
    }
    list()
  } catch (error) { report(error) }
  finally { $('#save').disabled = false }
}
window.onbeforeunload = event => { if (dirty) event.preventDefault() }
window.onkeydown = event => {
  if ((event.metaKey || event.ctrlKey) && event.key === 's') {
    event.preventDefault()
    if (!$('#save').disabled) form.requestSubmit()
  }
}
async function refresh() {
  const result = await request('documents')
  $('#site').href = result.preview
  documents = result.documents.sort((a,b) => b.post.date.localeCompare(a.post.date))
  if (!dirty) select(documents.find(doc => doc.post.slug === selected?.post.slug) || documents[0] || null)
}
async function watch() {
  try {
    const status = await request('status')
    if (generation !== status.generation) {
      generation = status.generation
      if (!dirty) await refresh()
      else preview()
    }
    if (status.error) $('#build').textContent = status.error
  } catch (error) { report(error) }
  setTimeout(watch, 1500)
}
watch()
