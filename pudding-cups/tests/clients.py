"""Exercise the terminal client with a real PTY, and authenticated node reuse."""
import os
from pathlib import Path
import pty
import select
import signal
import subprocess
import tempfile
import time
from unittest.mock import patch
import sys

from identities import EXE, ENV, server

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# Keys and signatures are the Lean program's work.
sys.pudding_cups_executable = str(EXE)
import pudding_cups
import clients


def until(fd, text):
    data = b""
    deadline = time.monotonic() + 15
    while text not in data and time.monotonic() < deadline:
        if select.select([fd], [], [], .5)[0]:
            data += os.read(fd, 65536)
    assert text in data, (text, data[-500:])


def test_clients():
    with tempfile.TemporaryDirectory() as tmp:
        project=Path(tmp)
        # A nonzero screen size makes curses usable on a newly allocated PTY.
        import fcntl, struct, termios
        master,slave=pty.openpty()
        fcntl.ioctl(slave,termios.TIOCSWINSZ,struct.pack("HHHH",32,100,0,0))
        proc=subprocess.Popen([EXE,"--port","0"],cwd=project,env=dict(ENV,TERM="xterm-256color"),
                              stdin=slave,stdout=slave,stderr=slave,start_new_session=True)
        os.close(slave)
        try:
            until(master,b"Bounties & open tasks")
            os.write(master,b"jjjj\n")
            until(master,b"Join cup")
            os.write(master,b"q")
            until(master,b"Bounties & open tasks")
            os.write(master,b"q")
            # Keep draining terminal output while curses restores the screen.
            deadline=time.monotonic()+10
            last=b""
            while proc.poll() is None and time.monotonic()<deadline:
                if select.select([master],[],[],.1)[0]:
                    try:
                        last=(last+os.read(master,65536))[-2000:]
                    except OSError:
                        break
            assert proc.poll()==0, (proc.poll(),last)
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid,signal.SIGTERM)
                proc.wait()
            os.close(master)
        with server(project,"default",workspace=True) as url:
            row = clients.request(url,"workspace")["identity"]
            with patch.object(pudding_cups,"ROOT",project.resolve()):
                assert clients.existing(url,row)
            assert not clients.existing(url,dict(row,id="0"*64))
            with patch("clients.webbrowser.open",return_value=True) as launch:
                clients.open_client("web",url)
                launch.assert_called_once_with(url+"/",new=2)
    print("Passed terminal navigation and quit, browser dispatch, and authenticated node reuse.")


if __name__=="__main__":
    test_clients()
