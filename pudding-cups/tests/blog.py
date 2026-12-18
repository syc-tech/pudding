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
from blog_snapshot import snapshot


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


def share(posts, excerpt):
    # Two separate signed replicas, with an in-process transport.
    cups.initialize(False)
    with cups.database(True) as db:
        for name in ("dmn", "scl"):
            cups.create(db, name)
        author, reader = [cups.resolve_identity(db, n) for n in ("dmn", "scl")]
    gid = groups.create(author, "Computing with graphs", [reader["id"]])

    def exchange(sender, recipient, join=False):
        with cups.database(True) as db:
            groups.merge(db, recipient, gid, groups.read(db, sender["id"], gid), joining=join)

    exchange(author, reader, True)
    exchange(reader, author)
    module = groups.append(author, gid, dict(kind="module", format="markdown",
                                           title="Fosforescent Evaluation Mechanism", parents=[gid]))
    exchange(author, reader)
    groups.approve(reader, gid, module)
    exchange(reader, author)
    revision = groups.append(author, gid, dict(kind="markdown", module=module, parents=[module],
                                              text=excerpt, publish=True))
    exchange(author, reader)
    try:
        snapshot(reader, gid, revision, posts)
    except ValueError:
        pass
    else:
        raise AssertionError("pending revision was visible")
    groups.approve(reader, gid, revision)
    exchange(reader, author)
    pin = snapshot(reader, gid, revision, posts)
    assert pin == cups.digest(excerpt.encode())
    print(f"Cup {gid}\nRevision {revision}\nSnapshot {pin}")
    return pin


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
        posts = Path(tmp)
        with workspace():
            pin = share(posts, excerpt)
        # The authoring workspace, both private keys and the DB are gone.
        name = "computing-with-geometry"
        article = (scl / "src/posts/md" / (name + ".md")).read_text()
        marker = "However there's another way"
        assert article.count(marker) == 1
        quote = (f'From [{page["title"]}](https://davidmnoll.github.io/blog/fosExplanation/) '
                 f'via Pudding Cups\n\n```cup\n{pin}\n```\n\n')
        (posts / (name + ".md")).write_text(article.replace(marker, quote + marker))
        subprocess.run(["node", "scripts/site.js", "--cup-preview", "--watch"], cwd=scl,
                       env=dict(os.environ, PUDDING_ROOT=str(ROOT), PUDDING_POSTS=str(posts)), check=True)
        output = scl / "_cup-preview/blog" / name / "index.html"
        html = output.read_text()
        assert f"<blockquote><p>{excerpt}</p></blockquote>" in html
        assert "syntax tree" in html and ".pudding-cups" not in html
        assert "I would like to eventually treat the store" not in html
        (posts / ".cups" / (pin + ".md")).write_text("changed")
        result = subprocess.run([binary, posts], capture_output=True)
        assert result.returncode and b"changed Cup snapshot" in result.stderr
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
