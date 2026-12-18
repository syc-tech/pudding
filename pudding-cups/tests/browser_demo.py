"""Rehearse the guided demo through the web UI with Playwright and Chrome."""
from playwright.sync_api import expect, sync_playwright

from demo import BOUNTY, CUP, TERM, workshop


def click(page,label):
    page.get_by_role("button",name=label,exact=True).click()


def commit(page):
    expect(page.locator("#commit")).to_have_text("Commit (1)",timeout=15000)
    page.locator("#commit").click()
    expect(page.get_by_role("dialog").locator("pre").first).to_contain_text("diff --git")
    click(page,"Commit changes")
    expect(page.get_by_role("dialog")).to_be_hidden(timeout=30000)


def sync(page):
    click(page,"Sync group")
    expect(page.get_by_role("status")).to_have_text("Group synchronized")


def search(observer,visible):
    click(observer,"Search")
    result=observer.get_by_text(BOUNTY,exact=True)
    if visible:
        expect(result).to_be_visible()
    else:
        expect(observer.get_by_text("No matching open tasks or bounties.")).to_be_visible()
        expect(result).to_have_count(0)
    expect(observer.get_by_text("3 responding nodes",exact=False)).to_be_visible()


def test_demo():
    with workshop() as urls, sync_playwright() as pw:
        browser=pw.chromium.launch(channel="chrome")
        pages={}
        for name,url in urls.items():
            page=browser.new_page()
            page.goto(url)
            expect(page.locator("#identity")).to_have_text(name)
            pages[name]=page
        issuer,author,observer=(pages[k] for k in ("Bea","Ari","Sam"))
        click(observer,"Bounties & open tasks")
        observer.get_by_role("searchbox").fill(BOUNTY)
        search(observer,False)
        for page in (issuer,author):
            page.locator("nav [data-tab=caps]").click()
            click(page,CUP)
            click(page,"Tasks & bounties")
        click(issuer,"Propose mesh publication")
        commit(issuer)
        expect(issuer.get_by_text("Waiting for Ari",exact=False)).to_contain_text("approve publication")
        sync(author)
        click(author,"Publish bounty")
        commit(author)
        sync(author)
        search(observer,True)
        observer.locator("nav [data-tab=caps]").click()
        click(observer,CUP)
        expect(observer.get_by_role("button",name=BOUNTY)).to_be_visible()
        click(observer,"Bounties & open tasks")
        click(author,"Tasks & bounties")
        author.get_by_text("Submit a proof",exact=True).click()
        term=author.get_by_label("Lean term")
        term.fill("True.intro")
        click(author,"Submit proof")
        expect(author.get_by_role("status")).to_contain_text("Lean rejected")
        term.fill(TERM)
        click(author,"Submit proof")
        commit(author)
        expect(author.get_by_text("Waiting for Bea",exact=False)).to_contain_text("accept the proof from Ari")
        sync(issuer)
        click(issuer,"Accept proof")
        commit(issuer)
        sync(issuer)
        click(issuer,"Points")
        row=issuer.get_by_role("row").filter(has_text="Ari")
        expect(row.get_by_role("cell",name="10",exact=True)).to_be_visible()
        expect(row.get_by_role("cell",name="100.00%",exact=True)).to_be_visible()
        search(observer,False)
        click(issuer,"Object tree")
        click(issuer,BOUNTY)
        expect(issuer.get_by_role("heading",name=BOUNTY)).to_be_visible()
        issuer.get_by_role("button",name=TERM+" · ",exact=False).click()
        expect(issuer.get_by_text(TERM,exact=True).last).to_be_visible()
        expect(issuer.get_by_role("button",name="Git",exact=True)).to_have_count(0)
        click(issuer,"History")
        expect(issuer.get_by_text("Save a private copy")).to_be_visible()
        browser.close()


def test_account_tabs():
    import json
    import tempfile
    from pathlib import Path
    from identities import cli,server
    from workspace import action
    with tempfile.TemporaryDirectory() as tmp:
        project=Path(tmp)
        cli(project,"new","second")
        (project/"other.txt").write_text("Second file")
        (project/"example.txt").write_text("A local file")
        cli(project,"publish","example.txt",identity="default")
        uid=json.loads(cli(project,"status",identity="second"))["id"]
        with server(project,"default",sync_cups=True) as url, sync_playwright() as pw:
            browser=pw.chromium.launch(channel="chrome")
            context=browser.new_context()
            one,two=context.new_page(),context.new_page()
            for page in (one,two):
                page.goto(url)
                expect(page.get_by_role("heading",name="Home")).to_be_visible()
            one.locator("nav [data-tab=caps]").click()
            click(one,"Create a cup")
            expect(one.get_by_label("Cup name")).to_be_visible()
            expect(one.get_by_role("button",name="Join a cup")).to_have_count(0)
            click(one,"Back to cups")
            click(one,"Join a cup")
            expect(one.get_by_label("Invitation")).to_be_visible()
            click(one,"Home")
            click(one,"Notes and modules")
            expect(one.get_by_text("Add a note or module")).to_be_visible()
            click(one,"Files")
            file=one.locator("article").filter(has=one.get_by_text("example.txt",exact=True))
            file.get_by_text("Share from a cup").click()
            file.get_by_role("button",name="Seed file").click()
            commit(one)
            expect(file.get_by_text("Serving from this cup")).to_be_visible()
            file.get_by_role("button",name="Request stop seeding").click()
            commit(one)
            expect(file.get_by_role("button",name="Seed again")).to_be_visible()
            one.locator("#commit").click()
            for path in ("example.txt","other.txt"):
                one.get_by_label("Project-relative path").fill(path)
                click(one,"Stage file")
                expect(one.get_by_role("checkbox",name=path)).to_be_checked()
            one.get_by_role("checkbox",name="other.txt").uncheck()
            click(one,"Commit changes")
            expect(one.get_by_role("dialog")).to_be_hidden()
            expect(one.locator("#commit")).to_have_text("Commit (1)")
            staged=action(url,"staged")
            assert [r["args"]["path"] for r in staged]==["other.txt"]
            ws=action(url,"workspace")
            personal=next(g for g in ws["groups"] if g["id"]==ws["personal"])
            change=next(e for e in personal["events"] if e["kind"]=="git-change")
            diff=action(url,"git-diff",gid=personal["id"],event=change["id"])["diff"]
            assert "+A local file" in diff and "other.txt" not in diff
            commit(one)
            two.get_by_label("Switch account").select_option(uid)
            expect(two.locator("#identity")).to_have_text("second")
            click(two,"Profile")
            two.get_by_label("Display name").fill("Second account")
            click(two,"Stage profile")
            commit(two)
            expect(two.locator("#identity")).to_have_text("Second account")
            one.reload()
            expect(one.locator("#identity")).to_have_text("default")
            assert action(url,"workspace")["profile"] is None
            assert action(url,"workspace",_account=uid)["profile"]["id"]==uid
            two.reload()
            expect(two.locator("#identity")).to_have_text("Second account")
            browser.close()


if __name__=="__main__":
    test_demo()
    test_account_tabs()
    print("Browser rehearsal passed: publication, rejected proof, approved proof and payout.")
