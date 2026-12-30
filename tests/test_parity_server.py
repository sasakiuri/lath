"""Failure controls for the public Lean server handshake."""

from pathlib import Path
import tempfile
import unittest

from tools.parity_server import packet, responses, sites


class ParityServer(unittest.TestCase):
    @staticmethod
    def frame(text):
        body = text.encode()
        return f"Content-Length: {len(body)}\r\n\r\n".encode() + body

    def test_protocol_sites(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / "Server"
            folder.mkdir()
            (folder / "File.lean").write_text(
                '-- "textDocument/invented"\n| "initialize"\n| "$/lean/fileProgress"\n')
            self.assertEqual(sites(Path(tmp)), {
                "initialize": [["Server/File.lean", 2]],
                "$/lean/fileProgress": [["Server/File.lean", 3]],
            })

    def test_protocol_frames(self):
        first = self.frame('{"jsonrpc":"2.0","id":1,"result":{"name":"λ"}}')
        last = self.frame('{"jsonrpc":"2.0","id":2,"result":null}')
        watcher = packet("client/registerCapability", {
            "registrations": [{"method": "workspace/didChangeWatchedFiles"}]}, "register_lean_watcher")
        data = first + watcher + last
        self.assertEqual(responses(data)["name"], "λ")
        for changed in (data[:-1], first + last, first + data, data + b"trailing",
                        data.replace(b"workspace", b"workplace"), data.replace(b"null", b"true")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                responses(changed)
