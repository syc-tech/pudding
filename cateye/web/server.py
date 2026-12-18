"""Optional localhost viewer; exports are saved in the launch directory."""
import argparse
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import secrets
import subprocess
import xml.etree.ElementTree as ET


def make_handler(html, destination, token):
    class Handler(BaseHTTPRequestHandler):
        def respond(self, code, content, mime="application/json"):
            self.send_response(code)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(content)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(content)

        def do_GET(self):
            if self.path not in ("/", "/index.html"):
                return self.respond(404, b'{"error":"Not found"}')
            try:
                # Read the generated file per request so rebuilding only needs a browser refresh.
                page = html.read_text() if isinstance(html, Path) else html
            except OSError:
                return self.respond(500, b'{"error":"Could not read the generated viewer. Rebuild and refresh."}')
            self.respond(200, page.replace("__CATEYE_SAVE_TOKEN__", token).encode(), "text/html; charset=utf-8")

        def do_POST(self):
            if self.path not in ("/export-svg", "/export-lean"):
                return self.respond(404, b'{"error":"Not found"}')
            if not secrets.compare_digest(self.headers.get("X-Cateye-Token", ""), token):
                return self.respond(403, b'{"error":"Reload the local viewer before saving."}')
            try:
                length = int(self.headers.get("Content-Length", "0"))
                if not 0 < length <= 10_000_000:
                    return self.respond(413, b'{"error":"SVG must be between 1 byte and 10 MB."}')
                if self.path == "/export-lean":
                    if length > 1_000_000:
                        return self.respond(413, b'{"error":"Lean scaffold exceeds 1 MB."}')
                    source = self.rfile.read(length).decode("utf-8")
                    if not source.strip() or "\x00" in source:
                        raise ValueError("Expected Lean source text")
                    stamp = datetime.now(timezone.utc).strftime("%Y%m%d%H%M%S%f")
                    path = destination / f"CateyeDraft{stamp}.lean"
                    with path.open("x", encoding="utf-8") as stream:
                        stream.write(source)
                    # Lean checks the actual saved module, including imported declarations.
                    # Argument arrays avoid shell interpolation; existing modules are never edited.
                    try:
                        checked = subprocess.run(
                            ["lake", "env", "lean", str(path.resolve())], cwd=destination,
                            capture_output=True, text=True, timeout=90)
                        verified = checked.returncode == 0
                        diagnostics = (checked.stdout + checked.stderr)[-24000:]
                    except subprocess.TimeoutExpired:
                        verified, diagnostics = False, "Lean verification timed out after 90 seconds."
                    except OSError as error:
                        verified, diagnostics = False, f"Could not run Lean: {error}"
                    return self.respond(200, json.dumps({"file": str(path), "module": path.stem,
                        "verified": verified, "diagnostics": diagnostics}).encode())
                svg = self.rfile.read(length)
                if b"<!DOCTYPE" in svg.upper() or b"<!ENTITY" in svg.upper():
                    raise ValueError("SVG document declarations are not supported")
                root = ET.fromstring(svg)
                if root.tag != "{http://www.w3.org/2000/svg}svg":
                    raise ValueError("Expected an SVG document")
                stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-%f")
                path = destination / f"cateye-{stamp}.svg"
                # A unique name preserves earlier exports; the request never controls the path.
                with path.open("xb") as stream:
                    stream.write(svg)
                self.respond(200, json.dumps({"file": str(path)}).encode())
            except (ValueError, UnicodeError, ET.ParseError) as error:
                self.respond(400, json.dumps({"error": str(error)}).encode())
            except OSError:
                self.respond(500, b'{"error":"Could not write the export in the launch directory."}')

    return Handler


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("html", type=Path)
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    html = args.html.resolve()
    destination = Path.cwd()
    token = secrets.token_urlsafe(32)
    Handler = make_handler(html, destination, token)
    server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    print(f"Cateye: http://127.0.0.1:{server.server_port}", flush=True)
    print(f"Save SVG writes to {destination}. Press Ctrl-C to stop.", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
