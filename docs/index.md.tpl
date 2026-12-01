# {{ site.title }}

Pudding stores Lean values as triples in a single `.pudding` file. The file
contains no types. Your application turns a Lean type into a pattern and
matches objects against it. For example, `db.query Page "public"` returns every
object in the public scope that has the structure of a page. Pages with identical content blocks share those blocks in the database.

## Serve these docs

Run `lake exe pudding` from this directory and open
[the homepage](http://127.0.0.1:8080/). The server can read the Markdown
templates in memory before a database exists. After editing a template or `site.yml`, run
`lake exe pudding import` in another terminal and refresh the page.

Fetch [the public API response](/api/site) to use the same content in another
frontend. Use `lake exe pudding render` to publish a static copy to `dist/`.

Put photos, videos, music, and PDFs in `static/assets/`. The build copies
them to `dist/assets/` with their filenames and subdirectories intact.


## Markdown interchange

Use `lake exe pudding import` to load the templates into typed pages.
Use `lake exe pudding render` to render those saved pages directly to HTML.
To write the saved content as ordinary Markdown, run
`lake exe pudding export ../exported-docs` with a new destination directory.

## Typed forms

[Edit a movie title](/movies.html). The movie picker queries the screening
collection. Arrival accepts a catalog title or a newly entered title. Alien
uses catalog titles, and Solaris asks for a new title.
