// Static links work directly. Redirect bookmarks made by the old hash router.
if (/^#\/(?![\/\\])/.test(location.hash)) location.replace(location.origin + location.hash.slice(1))

const menu = document.getElementById('site-menu')
const toggle = document.getElementById('toggle-menu')
toggle.onclick = () => {
  menu.showModal()
  toggle.setAttribute('aria-expanded', 'true')
}
menu.onclose = () => toggle.setAttribute('aria-expanded', 'false')
document.getElementById('close-menu').onclick = () => menu.close()
menu.onclick = event => {
  const rect = menu.getBoundingClientRect()
  if (event.target.closest('a') || event.clientX < rect.left || event.clientX > rect.right) menu.close()
}

const topButton = document.getElementById('top')
topButton.onclick = () => window.scrollTo({ top: 0, behavior: 'smooth' })
new ResizeObserver(() => {
  topButton.hidden = document.body.offsetHeight <= window.innerHeight
}).observe(document.body)

const more = document.getElementById('more')
if (more) {
  // No script? All posts are already linked from the listing.
  const posts = [...document.querySelectorAll('#posts > li')]
  let count = 0
  function showNext() {
    count += 10
    posts.forEach((post, i) => { post.hidden = i >= count })
    more.hidden = count >= posts.length
  }
  more.querySelector('button').onclick = showNext
  showNext()
}
