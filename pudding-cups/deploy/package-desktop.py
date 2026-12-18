"""Build desktop installation archives from the committed source at HEAD."""
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / ".lake" / "dist"
INSTALLER = "Install Pudding Cups.command"


def run(*args, cwd, **kwargs):
    subprocess.run(args, cwd=cwd, check=True, **kwargs)


def main():
    system = {"Darwin": "macos", "Linux": "linux"}[platform.system()]
    arch = platform.machine().lower()
    name = f"pudding-cups-{system}-{arch}"
    OUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        source = work / "pudding-cups-source.zip"
        run("git", "archive", "--format=zip", "--prefix=pudding-cups-source/",
            "-o", source, "HEAD", cwd=ROOT)
        # unzip preserves the executable mode on the installation script.
        run("unzip", "-q", source, cwd=work)
        tree = work / "pudding-cups-source"
        env = os.environ.copy()
        if system == "macos":
            env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
        run("lake", "build", "pudding-cups", cwd=tree, env=env)
        target = ROOT / ".lake" / "desktop-target"
        run("cargo", "build", "--locked", "--release", "--manifest-path", "pudding-cups/desktop/Cargo.toml",
            "--target-dir", target, cwd=tree, env=env)
        archive = work / (name + ".zip")
        with ZipFile(archive, "w", compression=ZIP_DEFLATED) as package:
            for path, dest in [(tree / "pudding-cups" / INSTALLER, INSTALLER), (tree / "lean-toolchain", "lean-toolchain"),
                               (tree / ".lake/build/bin/pudding-cups", "bin/pudding-cups"),
                               (target / "release/pudding-cups-window", "bin/pudding-cups-window"),
                               (tree / "pudding-cups/crypto/vendor/LICENSE", "licenses/libhydrogen"),
                               (tree / "pudding-cups/ui/vendor/KATEX-LICENSE", "licenses/KaTeX"),
                               (tree / "pudding-cups/ui/vendor/MARKDOWN-IT-LICENSE", "licenses/markdown-it")]:
                package.write(path, f"{name}/{dest}")
        sums = work / "SHA256SUMS"
        sums.write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
                                for p in (archive, source)))
        for artifact in (archive, source, sums):
            artifact.replace(OUT / artifact.name)
            print(OUT / artifact.name)


if __name__ == "__main__":
    main()
