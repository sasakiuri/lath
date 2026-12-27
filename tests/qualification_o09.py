"""O09. Check the offline dev session against handwritten edges and clean checks."""

from contextlib import contextmanager
from html import unescape
import json
import os
from pathlib import Path
import select
import signal
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

from tests import qualification_typesetting as tex
from tests.qualification_editor import channel
from tests.qualification_j01 import packet, revision, snapshot, write
from tests.qualification_j02 import BufferCase
from tests.qualification_modules import BINARY, unique
from tests.qualification_o05 import Inspection, MATH

PREVIEW = "$/lath/previewStatus"
BASE = tex.BASE + """lemma initial
  show (1 : ℕ) = 1
proof
  by reflexivity
end
"""
CHAIN = """reference Base.initial
lemma middle
  show (1 : ℕ) = 1
proof
  by Base.initial
end
theorem finalClaim
  show (1 : ℕ) = 1
proof
  by middle
end
"""
RESULT = tex.RESULT.replace("cite Order", CHAIN + "cite Order")
GAP = BASE.replace("by reflexivity", "by ?gap")
FILES = ("Base.lath", "Result.lath")
NAMES = ("Study.Base.next", "Study.Base.initial", "Study.Result.higher",
         "Study.Result.middle", "Study.Result.finalClaim")
EDGES = ((), (), (0,), (1,), (3,))
LABELS = ("L1", "L3", "L5", "L6", "L7")

def files(base=BASE, result=RESULT):
    book = tex.encode([1, "sources", [["Order", tex.CITATION]]])
    name = f"sources.{tex.digest(book)}.bib"
    manifest = tex.MANIFEST + f'\n[paper]\nbibliography = "{name}"\n'
    return {FILES[0]: base, FILES[1]: result, "lath.toml": manifest, name: book}


EXPECTED = {s: (v, tex.EXPECTED[s]) for s, v in MATH.items()}
EXPECTED["(1 : ℕ) = 1"] = ("((1:ℕ)=1)", r"((1 : \mathbb{N}) = 1)")
EXPECTED["n + 2"] = ("(n+2)", "(n + 2)")

def follow_edges(test, page, broken):
    """Exercise the links and status changes in a script-free offline reader."""
    from playwright.sync_api import sync_playwright
    import shutil

    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=shutil.which("chromium"), headless=True)
        context = browser.new_context(java_script_enabled=False, offline=True)
        view = context.new_page()
        requests = []
        view.on("request", lambda r: requests.append(r.url))
        for current, state in [(page, "Verified"), (broken, "Incomplete"), (page, "Verified")]:
            view.set_content(current["html"])
            test.assertEqual(view.locator("#L3 .state").inner_text(), state)
            test.assertEqual(view.locator("#L7 .state").inner_text(), state)
            test.assertEqual(view.locator("#L5 .state").inner_text(), "Verified")
            test.assertEqual(view.locator(".goals").count(), int(current is broken))
            if current is broken:
                test.assertIn("?gap", view.locator(".goals").inner_text())
            for start, direction, end in [("L7", "uses", "L6"), ("L6", "uses", "L3"),
                                          ("L3", "usedBy", "L6"), ("L6", "usedBy", "L7")]:
                anchor = view.locator(f'#{start} [data-direction="{direction}"] a')
                test.assertEqual(anchor.count(), 1)
                anchor.focus()
                view.keyboard.press("Enter")
                test.assertEqual(view.locator(":focus").get_attribute("id"), end)
        test.assertEqual(requests, [])
        print("  offline reader followed both directions through edit and undo", flush=True)
        browser.close()


class Live(BufferCase):
    def setUp(self):
        super().setUp()
        self.files = files()
        self.primary = FILES[0]
        self.uris = [(self.root / name).as_uri() for name in FILES]

    @contextmanager
    def dev(self):
        self.lock()
        with channel(self, "dev", "--root", self.root, with_process=True) as session:
            self.send, self.receive, self.process = session
            init = self.call("initialize", capabilities={})
            self.assertEqual(init["capabilities"]["experimental"],
                             {"lathPreview": 1, "lathProofImpact": True})
            self.send(packet("initialized"))
            self.base = self.opened_status(0, self.files[self.primary])
            yield
            self.assertIsNone(self.call("shutdown"))
            self.send(packet("exit"))
        self.assertEqual(snapshot(self.root), self.original)

    def request(self, state):
        self.counter += 1
        return packet("lath/preview", self.counter,
                      textDocument=dict(uri=state["uri"], version=state["version"]),
                      revision=state["revision"], snapshot=state["snapshot"])

    def statuses(self, state, *expected):
        for status in expected:
            event = self.receive()
            self.assertEqual(event.get("method"), PREVIEW, str(event)[:330])
            p = event["params"]
            self.assertEqual((p["request"], p["state"], p["verified"]), (self.counter, status, False))
            for key in ("uri", "version", "revision", "snapshot"):
                self.assertEqual(p[key], state[key])
            self.assertFalse(set(p) & {"graph", "html", "article", "claims"})

    def preview(self, state, *, failure=None, overlays=()):
        self.send(self.request(state))
        self.statuses(state, "unchecked", "checking")
        if failure is not None:
            self.statuses(state, "unavailable")
            return self.answer(self.counter, failure)
        result = self.answer(self.counter)
        for key in ("uri", "version", "revision", "snapshot"):
            self.assertEqual(state[key], result[key])
        self.assertIs(result["verified"], False)
        self.assertEqual(result["baseSnapshot"], self.base["snapshot"])
        self.assertEqual(result["overlays"], list(overlays))
        page = result["article"]
        self.assertEqual((page["format"], page["version"]), ("lath.preview", 1))
        self.assertEqual(result["state"], page["state"])
        self.assertEqual(result["snapshot"], page["snapshot"])
        self.assertEqual(result["lockSha256"], tex.digest((self.root / "lath.lock").read_bytes()))
        self.assertEqual(result["lockSha256"], page["lockSha256"])
        for key in ("html", "tex"):
            self.assertEqual(page[key + "Sha256"], revision(page[key]))
        self.assertIn(page["snapshot"], page["html"])
        parsed = Inspection(page["html"])
        self.assertEqual(len(parsed.ids), len(set(parsed.ids)))
        self.assertTrue(all(h.startswith("#") and h[1:] in parsed.ids for h in parsed.targets))
        self.assertNotIn("script", parsed.tags)
        self.assertNotIn(str(self.root), page["html"])
        print("  dev", page["snapshot"], page["state"], len(page["formulas"]), "formulas,",
              len(page["graph"]), "nodes,", len(parsed.targets), "links", flush=True)
        return page

    def clean(self, source, *, exit_code=0):
        """Separate files, fresh lock, independent CLI process, no overlays."""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            write(root, source)
            p = subprocess.run([BINARY, "build", root, "--lock"], capture_output=True, timeout=180)
            self.assertEqual((p.returncode, p.stderr), (0, b""), p.stdout[:500])
            before = snapshot(root)
            p = subprocess.run([BINARY, "verify", root, "--json"], capture_output=True, timeout=900)
            self.assertEqual((p.returncode, p.stderr), (exit_code, b""), p.stdout[:500])
            self.assertEqual(snapshot(root), before)
            return json.loads(p.stdout, object_pairs_hook=unique)["result"]

    def matches(self, page, clean, sources):
        """Cross-check the live view against all declarations and every displayed byte interval."""
        graph = page["graph"]
        checks = clean["summary"]["verification"]["declarations"]
        self.assertEqual(set(graph), {c["id"] for c in checks})
        for entry in checks:
            key = entry["id"]
            node = graph[key]
            self.assertIs(node["external"], False)
            for k in ("state", "verified", "coreSha256", "statementPreserved"):
                self.assertEqual(node[k], entry[k], (key, k))
            claim = clean["assessment"]["claims"][key]
            for k in ("unit", "source", "revision", "path", "state", "form", "axioms"):
                self.assertEqual(node[k], claim[k], (key, k))
            self.assertEqual(node["uses"], claim["dependencies"])
            self.assertEqual([{k: v for k, v in h.items() if k != "display"} for h in node["holes"]],
                             claim["holes"])
            if node["verified"]:
                self.assertIs(node["statementPreserved"], True)
                self.assertRegex(node["coreSha256"], r"^[a-f0-9]{64}$")
        html = page["html"]
        ranges = page["htmlRanges"]
        for rec in ranges["sources"]:
            item = page["items"][rec["item"]]
            text = sources[rec["path"]]
            self.assertEqual(item["revision"], revision(text))
            self.assertEqual(unescape(tex.excerpt(html, rec["generated"])), tex.excerpt(text, item["source"]))
        self.assertEqual(len(ranges["sources"]), sum(
            (item["form"] == "equation" or "claim" in item) for item in page["items"]))
        for n, (row, span) in enumerate(zip(page["formulas"], ranges["formulas"], strict=True)):
            math = ElementTree.fromstring(tex.excerpt(html, span))
            self.assertEqual(math.get("data-formula"), str(n))
            self.assertEqual(math.get("data-node"), row["id"])
            self.assertEqual(math.get("data-role"), row["role"])
            path = row["unit"].split(".")[-1] + ".lath"
            self.assertEqual(row["revision"], revision(sources[path]))
            raw = tex.excerpt(sources[path], row["source"])
            body, annotation = math[0]
            self.assertEqual(annotation.text, row["tex"])
            self.assertEqual(tex.excerpt(page["tex"], row["generated"]), row["tex"])
            self.assertEqual("".join(body.itertext()), EXPECTED[raw][0])
            self.assertEqual(row["tex"], EXPECTED[raw][1])
        self.assertEqual(Inspection(html).tags.count("math"), len(page["formulas"]))
        for item, span in zip(page["items"], ranges["items"], strict=True):
            if "claim" not in item:
                continue
            node = graph[item["claim"]]
            block = tex.excerpt(html, span)
            self.assertEqual((item["label"], item["state"]), (node["label"], node["state"]))
            self.assertIn(("data-state", node["state"]), Inspection(block).attrs)
            for key in ("uses", "usedBy"):
                marker = f'data-direction="{key}"'
                if not node[key]:
                    self.assertNotIn(marker, block)
                    continue
                links = block.split(marker, 1)[1].split("</div>", 1)[0]
                self.assertEqual(Inspection(links).targets, ["#" + graph[k]["label"] for k in node[key]])
                for dep in node[key]:
                    self.assertIn(f'<code>{dep}</code>', links)
            for hole in node["holes"]:
                self.assertIn("Open goals", block)
                self.assertIn(hole["name"], block)
                self.assertIn(hole["display"], unescape(block))
        print("  checked each display, formula, edge, reverse link and proof against clean inputs", flush=True)

    def chain(self, page, damaged=False):
        graph = page["graph"]
        self.assertEqual(set(graph), set(NAMES))
        self.assertEqual(len(page["formulas"]), 7)
        self.assertEqual(page["state"], "incomplete" if damaged else "verified")
        self.assertIs(page["verified"], not damaged)
        for i, name in enumerate(NAMES):
            node = graph[name]
            self.assertEqual(node["label"], LABELS[i])
            self.assertEqual(node["uses"], [NAMES[j] for j in EDGES[i]])
            self.assertEqual(node["usedBy"], [NAMES[j] for j, deps in enumerate(EDGES) if i in deps])
            state = "incomplete" if damaged and i in (1, 3, 4) else "verified"
            self.assertEqual(node["state"], state)
            self.assertIs(node["verified"], state == "verified")
            if damaged and i == 1:
                hole, = node["holes"]
                self.assertEqual(hole["name"], "?gap")
                self.assertEqual(tex.excerpt(GAP, hole["span"]), "?gap")
                self.assertIn("=", hole["display"])
            else:
                self.assertEqual(node["holes"], [])

    def test_imported_frontier(self):
        from tests.qualification_project_conversion import NAMES as ids, PATHS, inputs
        self.files = inputs()
        self.primary = PATHS[2]
        self.uris = [(self.root / self.primary).as_uri()]
        source = self.files[self.primary]
        edited = source.replace("reference Number.Base.value\r\n", "")
        self.assertNotEqual(edited, source)
        with self.dev():
            # Paper references still require a page. A mathematical use of
            # an imported theorem can link to a public boundary node.
            self.preview(self.base, failure=-32803)
            current = self.replace(0, 2, edited)
            page = self.preview(current, overlays=(self.primary,))
            graph = page["graph"]
            expected = {9: [2, 7], 10: [2, 5], 11: [2, 10], 12: []}
            self.assertEqual(set(graph), {ids[n] for n in (*expected, 2, 5, 7)})
            for i, uses in expected.items():
                self.assertFalse(graph[ids[i]]["external"])
                self.assertCountEqual(graph[ids[i]]["uses"], [ids[n] for n in uses])
            for i in (2, 5, 7):
                node = graph[ids[i]]
                self.assertTrue(node["external"])
                self.assertIsNone(node["uses"])
                self.assertEqual(node["usedBy"], [ids[j] for j, uses in expected.items() if i in uses])
                for k in ("path", "source", "proof", "holes"):
                    self.assertNotIn(k, node)
                self.assertIn(f'href="#{node["label"]}"', page["html"])
                self.assertIn(f'id="{node["label"]}"', page["html"])
            for i in (0, 1, 4):
                self.assertNotIn(ids[i], json.dumps(page))
            self.assertEqual(page["state"], "verified")

    def test_live_changes(self):
        good = self.clean(self.files)
        broken = self.clean(files(GAP), exit_code=1)
        with self.dev():
            page = self.preview(self.base)
            self.chain(page)
            self.matches(page, good, self.files)
            # The consumer's own version and bytes stay fixed through both edits.
            peer = self.opened_status(1, RESULT)
            damaged = self.replace(0, 2, GAP)
            self.assertNotEqual(damaged["snapshot"], self.base["snapshot"])
            self.send(self.request(peer))
            self.answer(self.counter, -32801)
            current = dict(peer, snapshot=damaged["snapshot"])
            preview = self.preview(current, overlays=(FILES[0],))
            self.chain(preview, damaged=True)
            self.matches(preview, broken, files(GAP))
            self.assertNotEqual(preview["htmlSha256"], page["htmlSha256"])
            fixed = self.replace(0, 3, BASE)
            self.assertEqual(fixed["snapshot"], self.base["snapshot"])
            result = self.preview(fixed)
            self.chain(result)
            self.matches(result, good, self.files)
            self.assertEqual(result, page)
            follow_edges(self, result, preview)

    def test_missing_and_changed_statement(self):
        removed = BASE[:BASE.index("lemma initial")]
        changed = BASE.replace("n + 1", "n + 2")
        clean = self.clean(files(changed), exit_code=1)
        with self.dev():
            self.chain(self.preview(self.base))
            current = self.replace(0, 2, removed)
            self.assertNotEqual(current["snapshot"], self.base["snapshot"])
            self.preview(current, failure=-32803)
            altered = self.replace(0, 3, changed)
            page = self.preview(altered, overlays=(FILES[0],))
            self.matches(page, clean, files(changed))
            self.assertEqual(page["graph"][NAMES[2]]["state"], "rejected")
            self.assertIs(page["verified"], False)
            self.assertEqual(page["formulas"][0]["tex"], "(n + 2)")
            self.chain(self.preview(self.replace(0, 4, BASE)))

    def test_cancel_and_supersede(self):
        with self.dev():
            self.chain(self.preview(self.base))
            request = self.request(self.base)
            self.send(request, packet("$/cancelRequest", id=self.counter))
            self.statuses(self.base, "unchecked", "checking", "unavailable")
            self.answer(self.counter, -32800)
            self.send(self.request(self.base), self.change(0, 2, {"text": GAP}))
            self.statuses(self.base, "unchecked", "checking", "unavailable")
            self.answer(self.counter, -32801)
            current = self.until_published(self.uris[0])
            self.chain(self.preview(current, overlays=(FILES[0],)), damaged=True)
            self.chain(self.preview(self.replace(0, 3, BASE)))
            print("  cancelled, superseded and recovered without a stale success", flush=True)

    def test_worker_recovery(self):
        with self.dev():
            page = self.preview(self.base)
            self.chain(page)
            # Terminate only this test session's attested, idle Lean child.
            # A pidfd cannot race with process identifier reuse.
            children = subprocess.check_output(
                ["ps", "--ppid", str(self.process.pid), "-o", "pid="], timeout=10)
            child, = map(int, children.split())
            handle = os.pidfd_open(child)
            try:
                proc = Path("/proc") / str(child)
                parent, = [int(line.split()[1]) for line in (proc / "status").read_text().splitlines()
                           if line.startswith("PPid:")]
                self.assertEqual(parent, self.process.pid)
                self.assertIsNone(self.process.poll())
                argv = (proc / "cmdline").read_bytes().split(b"\0")
                self.assertEqual(argv[1:], [b"--run", b"backends/lean/Main.lean", b""])
                self.assertEqual(Path(argv[0].decode()).name, "lean")
                signal.pidfd_send_signal(handle, signal.SIGTERM)
                waiter = select.poll()
                waiter.register(handle, select.POLLIN)
                self.assertTrue(waiter.poll(30000))
            finally:
                os.close(handle)
            self.preview(self.base, failure=-32803)
            again = self.preview(self.base)
            self.chain(again)
            self.assertEqual(page, again)
            print("  revoked worker withheld the article, replacement worker matched exactly", flush=True)

    def test_assumptions_and_request_boundary(self):
        self.files = files(tex.BASE, tex.CLAIMS)
        clean = self.clean(self.files, exit_code=1)
        with self.dev():
            request = self.request(self.base)
            request["params"]["approvals"] = [[revision(tex.CLAIMS), "original"]]
            self.send(request)
            self.answer(self.counter, -32602)
            request = self.request(self.base)
            del request["params"]["snapshot"]
            self.send(request)
            self.answer(self.counter, -32602)
            page = self.preview(self.base)
            self.matches(page, clean, self.files)
            self.assertEqual(len(page["formulas"]), 10)
            self.assertEqual(page["state"], "rejected")
            self.assertIn("Unapproved axiom", page["html"])
            self.assertEqual(page["html"].count("Assumptions <code>Study.Result.original</code>"), 2)
            self.assertIn("?missing", page["html"])
            self.assertEqual(page["graph"]["Study.Result.trial"]["state"], "conjecture")
        with self.session():
            self.assertNotIn("lathPreview", self.capabilities["experimental"])
            self.call("lath/preview", -32601)
        p = subprocess.run([BINARY, "dev"], capture_output=True, timeout=90)
        self.assertEqual((p.returncode, p.stdout), (2, b""))
        self.assertIn(b"dev --root DIR", p.stderr)
