"""Local DMN -> Cup -> SCL test. No peers, real identities or production changes."""
import json
import re
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from contextlib import contextmanager

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "pudding-cups"))
import pudding_cups as cups
import groups
from blog_publish import publish


@contextmanager
def workspace():
    previous = os.umask(0o077)
    root, state = cups.ROOT, cups.STATE
    try:
        with tempfile.TemporaryDirectory() as tmp:
            cups.ROOT = Path(tmp)
            cups.STATE = cups.state_dir(cups.ROOT)
            yield
    finally:
        cups.ROOT, cups.STATE = root, state
        os.umask(previous)


def share(exports, excerpt):
    # Two separate signed replicas, with an in-process transport.
    cups.initialize(False)
    with cups.database(True) as db:
        for name in ("dmn", "reviewer"):
            cups.create(db, name)
        author, reviewer = [cups.resolve_identity(db, n) for n in ("dmn", "reviewer")]
    gid = groups.create(author, "Computing with graphs", [reviewer["id"]])

    def exchange(sender, recipient, join=False):
        with cups.database(True) as db:
            groups.merge(db, recipient, gid, groups.read(db, sender["id"], gid), joining=join)

    exchange(author, reviewer, True)
    exchange(reviewer, author)
    module = groups.append(author, gid, dict(kind="module", format="markdown",
                                           title="Fosforescent Evaluation Mechanism", parents=[gid]))
    exchange(author, reviewer)
    groups.approve(reviewer, gid, module)
    exchange(reviewer, author)
    def approve(event):
        exchange(author, reviewer)
        groups.approve(reviewer, gid, event)
        exchange(reviewer, author)
        return publish(author, gid, module, exports)

    initial = groups.append(author, gid, dict(kind="markdown", module=module, parents=[module],
                                             text="Initial publication.", publish=True))
    assert publish(author, gid, module, exports) is None
    path = approve(initial)
    assert path.read_text() == "Initial publication."
    yield f"{gid}/{module}"
    revision = groups.append(author, gid, dict(kind="markdown", module=module, parents=[initial],
                                              text=excerpt, publish=True))
    assert publish(author, gid, module, exports).read_text() == "Initial publication."
    assert approve(revision) == path and path.read_text() == excerpt
    yield path
    withdrawal = groups.append(author, gid, dict(kind="unseed", parents=[revision]))
    assert approve(withdrawal) is None and not path.exists()


def test_blog():
    dmn, scl = ROOT.parent / "dmn-gh", ROOT.parent / "scl-gh"
    binary = ROOT / ".lake/build/bin/pudding-blog"
    sys.pudding_cups_executable = str(binary.with_name("pudding-cups"))
    os.environ["PUDDING_CUPS_NO_DEFAULT_PEER"] = "1"
    pages = json.loads(subprocess.check_output([binary, dmn / "src/posts/md", "--api"]))["pages"]
    page = next(p for p in pages if p["route"] == "blog/fosExplanation/index.html")
    # Publish just one plain paragraph from the headless Pudding response.
    [inline] = page["blocks"][1]["paragraph"]["body"]
    excerpt = inline["text"]["value"]
    assert excerpt.startswith("First, the way I'm storing") and "content ID" in excerpt
    with tempfile.TemporaryDirectory() as tmp:
        posts, exports = Path(tmp) / "scl", Path(tmp) / "dmn/public/cups"
        posts.mkdir()
        env = dict(os.environ, PUDDING_ROOT=str(ROOT), PUDDING_POSTS=str(posts),
                   PUDDING_CUP_SOURCE=str(exports))

        def build():
            subprocess.run(["node", "scripts/site.js", "--cup-preview", "--watch"], cwd=scl,
                           env=env, check=True)
            return (scl / "_cup-preview/blog/computing-with-geometry/index.html").read_text()

        with workspace():
            publication = share(exports, excerpt)
            ref = next(publication)
            name = "computing-with-geometry"
            article = (scl / "src/posts/md" / (name + ".md")).read_text()
            marker = "However there's another way"
            assert article.count(marker) == 1
            quote = (f'From [{page["title"]}](https://davidmnoll.github.io/blog/fosExplanation/) '
                     f'via Pudding Cups\n\n```cup\n{ref}\n```\n\n')
            (posts / (name + ".md")).write_text(article.replace(marker, quote + marker))
            source = posts / (name + ".md")
            original = source.read_bytes()
            assert "<blockquote><p>Initial publication.</p></blockquote>" in build()
            path = next(publication)
            html = build()
            assert f"<blockquote><p>{excerpt}</p></blockquote>" in html
            assert "Initial publication." not in html and "syntax tree" in html
            assert "I would like to eventually treat the store" not in html
            assert list(posts.iterdir()) == [source] and source.read_bytes() == original
            api = json.loads(subprocess.check_output([binary, posts, "--api"], env=env))
            assert {"quote": {"blocks": [page["blocks"][1]]}} in api["pages"][0]["blocks"]
            assert next(publication, None) is None and not path.exists()
        result = subprocess.run([binary, posts], env=env, capture_output=True)
        assert result.returncode and b"missing Cup" in result.stderr
        source.write_text(original.decode().replace(ref, "../secret"))
        result = subprocess.run([binary, posts], env=env, capture_output=True)
        assert result.returncode and b"invalid Cup" in result.stderr
        # Make the test page viewable from disk, without contacting the comment service.
        preview = scl / "_cup-preview/example.html"
        html = re.sub(r'<script src="https://giscus.app/.*?</script>', '', html, flags=re.S)
        for script in ("site", "background"):
            js = (preview.parent / "assets" / (script + ".js")).read_text()
            html = html.replace(f'<script type="module" src="/assets/{script}.js"></script>',
                                f'<script type="module">{js}</script>')
        preview.write_text(html.replace('href="/assets/site.css"', 'href="assets/site.css"')
                           .replace('src="/cropped-bg.jpg"', 'src="cropped-bg.jpg"')
                           .replace('href="/"', 'href="index.html"'))
        print(f"Passed. Open {preview}")


if __name__ == "__main__":
    test_blog()
