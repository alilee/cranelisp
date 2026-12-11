#!/usr/bin/env python3
"""Unit tests for spec coverage invalidation and reconciliation."""

import contextlib
import importlib.util
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


SCRIPT = Path(__file__).with_name("spec_coverage_reconcile.py")
SPEC = importlib.util.spec_from_file_location("reconcile", SCRIPT)
reconcile = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = reconcile
SPEC.loader.exec_module(reconcile)


class ClearedCoverageTests(unittest.TestCase):
    def test_cleared_marker_preserves_sprint_and_prior_covers(self):
        text = "[Uncovered S116 — was tests/spec_07_traits::occurrence]\n"
        match = reconcile.CLEARED_RE.search(text)
        self.assertIsNotNone(match)
        self.assertEqual(match.group("sprint"), "116")
        self.assertEqual(match.group("was"),
                         "tests/spec_07_traits::occurrence")

    def test_scan_classifies_cleared_separately_from_pending(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            md = root / "spec" / "sample.md"
            md.parent.mkdir()
            md.write_text(
                "## 1.2 Changed requirement "
                "[Uncovered S116 — was tests/sample::old_cover]\n"
            )
            scan = reconcile.scan_spec(md, root)
            self.assertEqual(len(scan.cleared), 1)
            self.assertEqual(scan.cleared[0].anchor, "1.2")
            self.assertEqual(scan.pending, [])

    def test_split_repl_leaf_uses_stable_compatibility_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            leaf = root / "repl" / "spec" / "18-redefinition.md"
            leaf.parent.mkdir(parents=True)
            leaf.write_text("## 18. Redefinition\n")
            self.assertEqual(
                reconcile.spec_md_for(leaf, root),
                "repl/spec/18-redefinition.md",
            )
            self.assertEqual(
                reconcile.logical_spec_md_for(leaf, root),
                "repl/spec.md",
            )
            self.assertEqual(
                reconcile.normalize_spec_path(
                    "repl/spec/18-redefinition.md §18.1"
                ),
                "repl/spec.md",
            )

    def test_split_leaf_scan_preserves_physical_location_and_cleared_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            leaf = root / "repl" / "spec" / "18-redefinition.md"
            leaf.parent.mkdir(parents=True)
            leaf.write_text(
                "## 18. Redefinition\n"
                "[Tested tests/sample::present]\n"
                "[Uncovered S121 — was tests/sample::old]\n"
            )
            (root / "tests").mkdir()
            (root / "tests" / "sample.rs").write_text("fn present() {}\n")
            scan = reconcile.scan_spec(leaf, root)
            self.assertEqual(len(scan.live), 1)
            self.assertEqual(len(scan.cleared), 1)
            self.assertEqual(
                reconcile.spec_md_for(scan.cleared[0].md, root),
                "repl/spec/18-redefinition.md",
            )


class StaleCoverageTests(unittest.TestCase):
    def run_mode(self, root, mode, *args):
        output = io.StringIO()
        with patch.object(sys, "argv", [str(SCRIPT), "--root", str(root),
                                       "--mode", mode, *args]):
            with contextlib.redirect_stdout(output):
                self.assertEqual(reconcile.main(), 0)
        return output.getvalue()

    # spec: AGENTS.md §Requirements/Test Traceability — section coverage comments
    def test_stale_reads_section_comments_without_treating_rows_as_sections(self):
        for rel, backref in (("spec/10-io.md", "spec/10-io.md"),
                             ("repl/spec/18-redefinition.md", "repl/spec.md")):
            with self.subTest(spec=rel), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                md = root / rel
                md.parent.mkdir(parents=True)
                original = (
                    "## 10.1 Covered section\n"
                    "<!-- coverage: [S127] -->\n"
                    "| Pending row | [S126] |\n"
                    "## 10.2 Uncovered sibling\n"
                    "<!-- coverage: [S125] -->\n"
                    "## 10.3 Cleared section\n"
                    "<!-- coverage: [Uncovered S127 — was tests/sample::cover] -->\n"
                )
                md.write_text(original)
                (root / "tests").mkdir()
                (root / "tests/sample.rs").write_text(
                    f"// spec: {backref} §10.1\n#[test]\nfn cover() {{}}\n"
                    f"// spec: {backref} §10.3\n#[test]\nfn cleared() {{}}\n"
                )
                report = self.run_mode(root, "stale")
                self.assertIn("WITH a covering test (1)", report)
                self.assertIn(f"{rel}:2  §10.1  [S127]", report)
                self.assertEqual(md.read_text(), original)
                self.run_mode(root, "apply-stale")
                self.assertEqual(md.read_text(), original.replace(
                    "<!-- coverage: [S127] -->",
                    "<!-- coverage: [Tested tests/sample::cover] -->"))
                self.assertIn("WITH a covering test (0)",
                              self.run_mode(root, "stale"))

    # spec: AGENTS.md §Requirements/Test Traceability — section coverage comments
    def test_apply_stale_limits_scope_and_replaces_only_pending_tag(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "spec").mkdir()
            (root / "tests").mkdir()
            original = (
                "## 10.1 Covered\n"
                "<!-- coverage: [Tested+Neg tests/sample::io_cover] "
                "[R2 S63 — pending] -->\n"
            )
            for name in ("10-io", "other"):
                (root / f"spec/{name}.md").write_text(original)
            (root / "tests/sample.rs").write_text(
                "// spec: spec/10-io.md §10.1\n#[test]\nfn io_cover() {}\n"
                "// spec: spec/other.md §10.1\n#[test]\nfn other_cover() {}\n"
            )
            report = self.run_mode(root, "apply-stale", "--stale-scope",
                                   "spec/10-io.md")
            self.assertIn("upgraded 1 [S] tags across 1 files", report)
            self.assertEqual((root / "spec/10-io.md").read_text(),
                             "## 10.1 Covered\n"
                             "<!-- coverage: [Tested+Neg tests/sample::io_cover] "
                             "[Tested tests/sample::io_cover] -->\n")
            self.assertEqual((root / "spec/other.md").read_text(), original)


if __name__ == "__main__":
    unittest.main()
