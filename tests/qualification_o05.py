"""O05. Check a paired offline paper against written mathematics and a live keyboard."""

from html import unescape
from html.parser import HTMLParser
import importlib.metadata
import shutil
import subprocess
import unittest
from xml.etree import ElementTree
import json

from tests import qualification_typesetting as tex
from tests.qualification_modules import BINARY, snapshot, unique


MATH = {
    "n + 1": "(n+1)",
    "∀ n : ℕ, Base.next n = n + 1": "(∀n∈ℕ,(Base.next\u2061(n)=(n+1)))",
    "n < Base.next n": "(n<Base.next\u2061(n))",
    "n ≤ m": "(n≤m)",
    "⊥": "⊥",
    **{f"∀ {name} : ℕ, {name} = {name}": f"(∀{name}∈ℕ,({name}={name}))" for name in "nmk"},
}
TEXT = {
    "verified": "Verified",
    "incomplete": "Incomplete",
    "unavailable": "Verification unavailable",
    "rejected": "Rejected",
    "conditional": "Conditional",
    "conjecture": "Conjecture",
}


class Inspection(HTMLParser):
    def __init__(self, page):
        super().__init__()
        self.ids, self.targets, self.tags, self.attrs = [], [], [], []
        self.feed(page)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        self.attrs.extend(attrs)
        for name, value in attrs:
            if name == "id":
                self.ids.append(value)
            elif name == "href":
                self.targets.append(value)


def navigate(test, html):
    """Use native fragment navigation with no script in the document or network."""
    from playwright.sync_api import sync_playwright

    command = shutil.which("chromium")
    test.assertIsNotNone(command)
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=command, headless=True)
        context = browser.new_context(java_script_enabled=False, offline=True)
        page = context.new_page()
        requests = []
        page.on("request", lambda r: requests.append(r.url))
        # Load the exact string without granting the browser filesystem
        # access. Even the initial load should produce zero requests.
        page.set_content(html)
        origin = page.url
        test.assertEqual(page.title(), "An order on the natural numbers")
        test.assertEqual(page.locator("math").count(), 4)
        test.assertEqual(page.locator("main h1").count(), 1)
        test.assertEqual(page.locator("#L4 .state").inner_text(), "Verified")
        test.assertIn("n ∈ ℕ", page.locator("#hyp-L4").inner_text())
        test.assertIn("by Lean lt_add_one n", page.locator("#proof-L4").inner_text())
        test.assertIn(tex.CITATION, page.locator("#B0").inner_text())
        test.assertIn("theorem higher", page.locator("#src-L4 code").last.text_content())

        def follow(target, *, reverse=False):
            # Every activation is a keyboard event. Check actual focus,
            # including the destination, instead of just the URL fragment.
            for _ in range(page.locator("a").count() + 3):
                page.keyboard.press("Shift+Tab" if reverse else "Tab")
                active = page.locator(":focus")
                if active.count() and active.get_attribute("href") == "#" + target:
                    test.assertEqual(active.evaluate("e => getComputedStyle(e).outlineStyle"), "solid")
                    page.keyboard.press("Enter")
                    page.wait_for_url(origin + "#" + target, timeout=5000)
                    test.assertEqual(page.locator(":focus").get_attribute("id"), target)
                    return
            test.fail(f"Fragment {target!r} unreachable by keyboard")

        follow("article")
        follow("L4")
        follow("hyp-L4")
        follow("proof-L4", reverse=True)
        follow("bibliography", reverse=True)
        follow("src-L4", reverse=True)
        follow("L4")
        follow("B0")
        for width in (320, 768, 1280):
            page.set_viewport_size({"width": width, "height": 800})
            test.assertLessEqual(page.locator("html").evaluate("e => e.scrollWidth"), width)
        test.assertEqual(requests, [])
        print("  Chromium", browser.version, "Playwright", importlib.metadata.version("playwright"),
              "keyboard destinations 8, viewport widths 320 768 1280, external requests 0", flush=True)
        browser.close()


class Reading(unittest.TestCase):
    setUp = tex.TypesettingTests.setUp
    run_probe = tex.TypesettingTests.run_probe
    project = tex.TypesettingTests.project
    formulas = tex.TypesettingTests.formulas
    test_rust_controls = tex.TypesettingTests.test_rust_controls

    def paired(self, report, count):
        self.formulas(report, count)
        page = report["html"]
        self.assertEqual(tex.digest(page.encode()), report["htmlSha256"])
        self.assertIn("default-src 'none'", page)
        parsed = Inspection(page)
        self.assertEqual(len(parsed.ids), len(set(parsed.ids)))
        self.assertTrue(all(h.startswith("#") and h[1:] in parsed.ids for h in parsed.targets))
        self.assertFalse({"script", "iframe", "img", "link", "base", "object", "form"} & set(parsed.tags))
        self.assertFalse(any(name.startswith("on") or name == "src" for name, _ in parsed.attrs))
        ranges = report["htmlRanges"]
        last = 0
        for n, (row, bounds) in enumerate(zip(report["formulas"], ranges["formulas"], strict=True)):
            self.assertGreaterEqual(bounds[0], last)
            last = bounds[1]
            math = ElementTree.fromstring(tex.excerpt(page, bounds))
            self.assertEqual(math.tag, "{http://www.w3.org/1998/Math/MathML}math")
            self.assertEqual(math.get("data-node"), row["id"])
            self.assertEqual(math.get("data-formula"), str(n))
            self.assertEqual(math.get("data-role"), row["role"])
            expression, original = math[0]
            self.assertEqual(original.get("encoding"), "application/x-tex")
            self.assertEqual(original.text, row["tex"])
            text = tex.excerpt(self.sources[row["unit"]], row["source"])
            self.assertEqual("".join(expression.itertext()), MATH[text])
        self.assertEqual(parsed.tags.count("math"), count)
        expected_states = [report["state"]] + [
            report["claims"][item["claim"]]["state"] for item in report["items"] if "claim" in item
        ]
        self.assertEqual([value for name, value in parsed.attrs if name == "data-state"], expected_states)
        displays = set()
        last = 0
        for n, (item, bounds) in enumerate(zip(report["items"], ranges["items"], strict=True)):
            block = tex.excerpt(page, bounds)
            self.assertGreaterEqual(bounds[0], last)
            last = bounds[1]
            self.assertIn(f'data-item="{n}"', block)
            self.assertIn(f'data-form="{item["form"]}"', block)
            if item["form"] == "reference":
                self.assertIn(f'href="#{item["label"]}"', block)
                self.assertIn(item["target"], block)
            elif item["form"] == "cite":
                self.assertIn(f'href="#B{item["entry"]}"', block)
                self.assertIn(item["key"], block)
            elif item["form"] == "equation":
                self.assertNotIn("data-state", block)
                displays.add(n)
            elif "claim" in item:
                claim = report["claims"][item["claim"]]
                if claim["state"] == "axiom":
                    expected = "Authorized axiom" if claim["authorized"] else "Unapproved axiom"
                else:
                    expected = TEXT[claim["state"]]
                self.assertIn(f'data-state="{claim["state"]}">{expected}<', block)
                self.assertIn(expected, tex.excerpt(report["tex"], item["generated"]))
                self.assertIn(f'href="#src-{item["label"]}"', block)
                displays.add(n)
        for source in ranges["sources"]:
            i = source["item"]
            displays.remove(i)
            row = report["items"][i]
            raw = tex.excerpt(self.sources[row["unit"]], row["source"])
            self.assertEqual(unescape(tex.excerpt(page, source["generated"])), raw)
        self.assertFalse(displays)
        print("  paired", len(report["items"]), "items,", count, "formulas,",
              len(parsed.targets), "resolved links,", report["state"], flush=True)
        return page

    def test_keyboard_and_parity(self):
        self.project()
        checked = self.run_probe("html-render")
        page = self.paired(checked, 4)
        self.assertIs(checked["verified"], True)
        self.assertIn(tex.CITATION, page)
        self.assertEqual(len(checked["references"]), 3)
        self.assertEqual(len(checked["citations"]), 1)
        plain = self.run_probe("render")
        self.assertNotIn("html", plain)
        for field in ("tex", "items", "formulas", "citations", "references", "bibliography", "snapshot"):
            self.assertEqual(plain[field], checked[field], field)
        navigate(self, page)

    def test_claims(self):
        self.project(tex.CLAIMS)
        approval = [[tex.digest(tex.CLAIMS.encode()), "original"]]
        approved = self.run_probe("html-render", approval)
        page = self.paired(approved, 10)
        self.assertIn("Subject to <code>Study.Result.original</code>", page)
        self.assertIn("Hypothesis <code>bound</code>", page)
        self.assertIn("?missing", page)
        self.assertIn("Authorized axiom", page)
        self.assertEqual(page.count('data-state="conditional"'), 2)
        self.assertFalse(approved["verified"])
        draft = self.run_probe("html-offline")
        page = self.paired(draft, 10)
        self.assertIn("Unapproved axiom", page)
        self.assertIn("Rejected", page)
        self.assertIn("Conjecture", page)
        self.assertNotIn(("data-state", "verified"), Inspection(page).attrs)

    def test_escaping_and_failure(self):
        payload = '</style><img src=x onerror="alert(1)"> & <script>1</script> #'
        prose = "prose " + tex.encode(payload).decode() + "\n"
        result = tex.RESULT.replace("reference higher", prose + "reference higher")
        self.project(result, base=tex.BASE.replace("\n", "\r\n"), entries=[["Order", payload]])
        for mode in ("html-offline", "html-cancel", "html-unbound"):
            report = self.run_probe(mode)
            page = self.paired(report, 4)
            self.assertFalse(report["verified"])
            self.assertEqual(report["state"], "unavailable")
            reason = "paper.backend_unavailable" if mode == "html-offline" else "paper.session_revoked"
            self.assertEqual(report["diagnostics"], [{"code": reason}])
            self.assertEqual({c["state"] for c in report["claims"].values()}, {"unavailable"})
            self.assertNotIn(("data-state", "verified"), Inspection(page).attrs)
            self.assertNotIn(payload, page)
            self.assertEqual(unescape(page).count(payload), 2)
            self.assertIn("&#13;\n", page)

    def test_publication(self):
        # Exercise the actual CLI for both the ordinary TeX and optional HTML output.
        source = self.base / "Notes.lath"
        source.write_bytes(b'title "An example"\nlemma same\nlet P : Prop\nassume h : P\nshow P\nproof\nby h\nend\n')
        def command(*args, code=0):
            p = subprocess.run([BINARY, "doc", source, *args], capture_output=True,
                               timeout=900, cwd=tex.ROOT)
            self.assertEqual((p.returncode, p.stderr), (code, b""), p.stdout[:500])
            return p.stdout

        before = snapshot(self.base)
        plain = command()
        self.assertTrue(plain.startswith(b"\\documentclass"))
        rendered = command("--html")
        self.assertTrue(rendered.startswith(b"<!doctype html>"))
        self.assertEqual(snapshot(self.base), before)
        destination = self.base / "Reading"
        args = ("--html", "--output", destination, "--json")
        envelope = json.loads(command(*args), object_pairs_hook=unique)
        answer = envelope["result"]
        self.assertEqual(answer["tex"].encode(), plain)
        self.assertEqual(answer["html"].encode(), rendered)
        self.assertEqual(list(destination.iterdir()), [destination / "article.html"])
        self.assertEqual((destination / "article.html").read_bytes(), rendered)
        self.assertEqual(answer["output"], {"file": "article.html", "sha256": tex.digest(rendered)})
        after = snapshot(self.base)
        self.assertEqual(json.loads(command(*args, code=2))["error"]["code"], "document.output")
        self.assertEqual(snapshot(self.base), after)
        self.assertNotIn(str(self.base), answer["html"])

    def test_missing_destination(self):
        # A linked import can supply mathematics without supplying a page.
        # A dangling paper link still blocks both published formats.
        from tests.qualification_project_conversion import inputs
        for name, source in inputs().items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source.encode())
        self.run_probe("lock")
        self.run_probe("html-offline", error="document.unresolved")
