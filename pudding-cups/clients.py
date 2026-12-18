"""Client lifecycle and the user-owned Lake desktop project."""
from contextlib import ExitStack
import errno
import hashlib
import json
import os
from pathlib import Path
import plistlib
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
from urllib.error import HTTPError
from urllib.request import Request
import webbrowser

import pudding_cups

SOURCE = Path(__file__).resolve().parent
WINDOW = "pudding-cups-window" + (".exe" if os.name == "nt" else "")
PROJECT_MARKER = ".pudding-cups-desktop-v1"


def request(url, /, op, **args):
    req = Request(url+"/node/events",data=pudding_cups.pack(pudding_cups.cup_events.event("ui."+op,args)),
                  headers={"Origin":url,"Content-Type":"application/json"})
    try:
        return json.loads(pudding_cups.fetch(req, 32*1024*1024))
    except HTTPError as error:
        raise ValueError("node request failed: "+error.read(4096).decode(errors="replace")) from error


def existing(url, user, policy=None):
    nonce=secrets.token_hex(24)
    try:
        env=request(url,"client-context",nonce=nonce)
        body=env["body"]
        pudding_cups.verify_signature(body,env["signature"],user["id"],"pudding-cups.client.v1")
        return (body["nonce"]==nonce and body["project"]==str(pudding_cups.ROOT) and
                (policy is None or all(body.get(k) is v for k,v in policy.items())))
    except pudding_cups.PEER_ERRORS:
        return False


def native_window():
    executable=Path(getattr(sys,"pudding_cups_executable","pudding-cups")).resolve()
    for candidate in (SOURCE/"native"/WINDOW, executable.parent/WINDOW,
                      executable.parent.parent.parent/"desktop-target"/"release"/WINDOW):
        if candidate.is_file():
            return candidate
    source=SOURCE/"desktop"
    fingerprint=hashlib.sha256()
    for path in sorted(p for p in source.rglob("*") if p.is_file() and "gen" not in p.relative_to(source).parts):
        fingerprint.update(path.read_bytes())
    target=pudding_cups.STATE/"native"/fingerprint.hexdigest()[:16]
    binary=target/"release"/WINDOW
    if not binary.is_file():
        if not shutil.which("cargo"):
            raise ValueError("install Cargo and Tauri build prerequisites, or place "+WINDOW+" beside pudding-cups")
        subprocess.run(["cargo","build","--locked","--release","--manifest-path",str(source/"Cargo.toml"),
                        "--target-dir",str(target)],check=True)
    return binary


def open_client(mode,url):
    if mode=="web":
        pudding_cups.require(webbrowser.open(url+"/",new=2),"could not open the browser; open "+url)
    elif mode=="gui":
        subprocess.run([str(native_window()),url+"/"],check=True)
    else:
        import tui
        tui.run(lambda op,**kw:request(url,op,**kw))


def start(args,user,server_class,handler,configure):
    mode="web" if args.web else "gui" if args.gui else "tui"
    headless=args.cmd=="serve" or (not args.web and not args.gui and not sys.stdin.isatty())
    port=7331 if args.port is None else args.port
    try:
        server=server_class((args.bind,port),handler)
    except OSError as error:
        if headless or error.errno!=errno.EADDRINUSE:
            raise
        url=f"http://127.0.0.1:{port}"
        if existing(url,user,{"serve_proofs":args.serve_proofs,"sync_cups":args.sync_cups,"forward":args.forward}):
            open_client(mode,url)
            return
        if args.port is not None:
            raise ValueError("requested port belongs to a different node") from error
        server=server_class((args.bind,0),handler)
    with server, ExitStack() as children:
        stop=threading.Event()
        try:
            server.terminal_client = mode=="tui" and not headless
            accounts={user["id"]:server}
            account_lock=threading.Lock()
            def account_url(uid):
                with account_lock:
                    node=accounts.get(uid)
                    return f"http://127.0.0.1:{node.server_port}" if node else None
            server.account_url=account_url
            def account_node(uid):
                with account_lock:
                    if uid in accounts:return accounts[uid]
                    with pudding_cups.database() as db:
                        selected=db.execute("SELECT * FROM users WHERE id=?",(uid,)).fetchone()
                    pudding_cups.require(selected is not None,"unknown local account")
                    node=children.enter_context(server_class(("127.0.0.1",0),handler))
                    node.account_url=account_url
                    node.account_node=account_node
                    node.terminal_client=server.terminal_client
                    configure(node,stop,selected,False)
                    threading.Thread(target=node.serve_forever,daemon=True).start()
                    children.callback(node.shutdown)
                    accounts[uid]=node
                    return node
            server.account_node=account_node
            configure(server,stop)
            if headless:
                server.serve_forever()
                return
            url=f"http://127.0.0.1:{server.server_port}"
            thread=threading.Thread(target=server.serve_forever,daemon=True)
            thread.start()
            try:
                open_client(mode,url)
                if mode=="web":
                    thread.join()
            finally:
                server.shutdown()
                thread.join()
        finally:
            stop.set()


INSTALL_MAIN = """import Lean

def main (args : List String) : IO UInt32 := do
  let exe ← IO.appPath
  let script := "import pathlib,sys; sys.pudding_cups_executable=sys.argv.pop(1); app=pathlib.Path(sys.pudding_cups_executable).resolve().parents[3]/'app'; sys.pudding_cups_crypto_executable=str(app/'native'/pathlib.Path(sys.pudding_cups_executable).name); sys.path.insert(0,str(app)); import pudding_cups; pudding_cups.entry()"
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-I", "-c", script, exe.toString] ++ args.toArray
  }
  child.wait
"""
INSTALL_LAKE = '''name = "pudding-cups-workspace"
version = "0.1.0"
defaultTargets = ["pudding-cups"]

[[lean_exe]]
name = "pudding-cups"
root = "Main"
'''


def atomic_write(path, content, mode=0o600):
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as out:
        out.write(content)
    os.chmod(out.name,mode)
    os.replace(out.name,path)


def install_desktop():
    lake=shutil.which("lake")
    pudding_cups.require(lake,"Lake is required for desktop installation")
    root=Path.home()/".pudding-cups"
    pudding_cups.require(not root.is_symlink() and (not root.exists() or (root/PROJECT_MARKER).is_file()),
                  "an unmanaged ~/.pudding-cups already exists")
    native=native_window()
    root.mkdir(mode=0o700,exist_ok=True)
    (root/PROJECT_MARKER).touch()
    # Stage only distributable code. Project databases and keys belong to the calling workspace.
    app=root/"app"
    app.mkdir(exist_ok=True)
    for name in ("pudding_cups.py","cup_events.py","cup_git.py","history.py","replication.py","node_ui.py","groups.py","bounties.py","clients.py","tui.py","lean-toolchain"):
        atomic_write(app/name,(SOURCE/name).read_bytes())
    for name in ("ui","desktop"):
        if (SOURCE/name).resolve()!=(app/name).resolve():
            shutil.copytree(SOURCE/name,app/name,dirs_exist_ok=True,ignore=shutil.ignore_patterns("gen","target"))
    (app/"native").mkdir(exist_ok=True)
    source=Path(getattr(sys,"pudding_cups_crypto_executable",sys.pudding_cups_executable))
    crypto=app/"native"/source.name
    if source.resolve()!=crypto.resolve():
        atomic_write(crypto,source.read_bytes(),0o755)
    if native.resolve()!=(app/"native"/WINDOW).resolve():
        atomic_write(app/"native"/WINDOW,native.read_bytes(),0o755)
    atomic_write(root/"Main.lean",INSTALL_MAIN.encode())
    atomic_write(root/"lakefile.toml",INSTALL_LAKE.encode())
    atomic_write(root/"lean-toolchain",(SOURCE/"lean-toolchain").read_bytes())
    subprocess.run([lake,"build"],cwd=root,check=True)
    if os.name=="nt":
        dest=Path(os.environ["APPDATA"])/"Microsoft/Windows/Start Menu/Programs/Pudding Cups.cmd"
        ensure_launcher(dest,"pudding-cups-desktop")
        atomic_write(dest,('@rem pudding-cups-desktop\r\n@cd /d "'+str(root)+'"\r\n@"'+lake+'" exe pudding-cups --gui\r\n').encode())
    else:
        launcher=("#!/bin/sh\n# pudding-cups-desktop\nexport PATH="+shlex.quote(str(Path(lake).parent))+
                  ':"$PATH"\ncd '+shlex.quote(str(root))+" || exit 1\nexec "+shlex.quote(lake)+" exe pudding-cups --gui\n").encode()
        if sys.platform=="darwin":
            dest=Path.home()/"Applications/Pudding Cups.app"
            binary=dest/"Contents/MacOS/Pudding Cups"
            if dest.exists():
                pudding_cups.require(binary.is_file(),"Pudding Cups.app already exists")
            ensure_launcher(binary,"pudding-cups-desktop")
            atomic_write(binary,launcher,0o755)
            info={"CFBundleName":"Pudding Cups","CFBundleDisplayName":"Pudding Cups","CFBundleExecutable":"Pudding Cups",
                  "CFBundleIdentifier":"org.puddingcups.launcher","CFBundlePackageType":"APPL","CFBundleVersion":"1"}
            atomic_write(dest/"Contents/Info.plist",plistlib.dumps(info))
        else:
            script=root/"launch-pudding-cups"
            atomic_write(script,launcher,0o755)
            dest=Path(os.environ.get("XDG_DATA_HOME",Path.home()/".local/share"))/"applications/pudding-cups.desktop"
            ensure_launcher(dest,"X-PuddingCups-Managed=true")
            quoted=str(script).replace("\\","\\\\").replace('"','\\"').replace("$","\\$").replace("`","\\`").replace("%","%%")
            atomic_write(dest,('[Desktop Entry]\nType=Application\nName=Pudding Cups\nExec="'+quoted+'"\nTerminal=false\nX-PuddingCups-Managed=true\n').encode(),0o755)
    print(f"Installed {dest}\nLake project: {root}")


def ensure_launcher(path, marker):
    pudding_cups.require(not path.is_symlink() and (not path.exists() or marker in path.read_text(errors="replace")),
                  "an unmanaged desktop launcher already exists at "+str(path))
    path.parent.mkdir(parents=True,exist_ok=True)
