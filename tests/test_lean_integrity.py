#!/usr/bin/env python3
"""Structural hygiene checks for the Mathematics212 Lean 4 library and repository."""
from __future__ import annotations

import json
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
SRC_DIR = LEAN_DIR / "Mathematics212"
ROOT_LEAN = LEAN_DIR / "Mathematics212.lean"
BLUEPRINT_TEX = ROOT / "blueprint" / "src" / "content.tex"
README_MD = ROOT / "README.md"

BANNED_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry placeholder"),
    (r"\badmit\b", "admit tactic"),
    (r"(?m)^\s*axiom\s+", "custom axiom declaration"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe declaration"),
    (r"\bimplemented_by\b", "implemented_by attribute"),
    (r"@\[extern\b", "extern attribute"),
    (r"\bLean\.ofReduceBool\b", "Lean.ofReduceBool"),
    (r"\bLean\.trustCompiler\b", "Lean.trustCompiler"),
]


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", text)


def collect_qualified_lean_declarations(lean_files: list[pathlib.Path]) -> set[str]:
    decls: set[str] = set()
    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|protected\s+|scoped\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+([A-Za-z0-9_.]+)"
    )
    for path in lean_files:
        stack: list[tuple[str, list[str]]] = []
        for raw_line in strip_lean_comments(path.read_text(encoding="utf-8")).splitlines():
            s = raw_line.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)$", s)
            if m_ns:
                stack.append(("ns", m_ns.group(1).split(".")))
                continue
            m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.]+))?$", s)
            if m_sec:
                sec_name = m_sec.group(1)
                stack.append(("sec", sec_name.split(".") if sec_name else []))
                continue
            if re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?$", s):
                if stack:
                    stack.pop()
                continue
            if re.match(r"^(?:@\[[^\]]*\]\s*)*private\b", s):
                continue
            m_decl = decl_re.match(s)
            if m_decl:
                ns_parts = [part for kind, parts in stack if kind == "ns" for part in parts]
                name = m_decl.group(1)
                decls.add(".".join([*ns_parts, name]) if ns_parts else name)
    return decls


class LeanIntegrityTests(unittest.TestCase):
    def test_all_submodules_imported_in_root(self):
        root_imports = set(
            re.findall(r"(?m)^import\s+Mathematics212\.([A-Za-z0-9_.]+)\s*$", ROOT_LEAN.read_text(encoding="utf-8"))
        )
        disk_modules = {
            ".".join(p.relative_to(SRC_DIR).with_suffix("").parts)
            for p in SRC_DIR.rglob("*.lean")
        }
        self.assertEqual(disk_modules - root_imports, set(), f"Unimported submodules: {sorted(disk_modules - root_imports)}")
        self.assertEqual(root_imports - disk_modules, set(), f"Missing submodule files: {sorted(root_imports - disk_modules)}")

    def test_single_root_namespace(self):
        for path in sorted(SRC_DIR.rglob("*.lean")):
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
            for ns in re.findall(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)\b", code):
                self.assertTrue(
                    ns == "Mathematics212" or ns.startswith("Mathematics212."),
                    f"Non-Mathematics212 namespace {ns!r} in {path.relative_to(ROOT)}",
                )

    def test_no_banned_shortcuts_or_custom_axioms(self):
        for path in [ROOT_LEAN, *sorted(SRC_DIR.rglob("*.lean"))]:
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
            for pattern, label in BANNED_LEAN_PATTERNS:
                self.assertIsNone(
                    re.search(pattern, code),
                    f"Banned construct ({label}) found in {path.relative_to(ROOT)}",
                )

    def test_blueprint_lean_tags_resolve_to_declarations(self):
        tex = BLUEPRINT_TEX.read_text(encoding="utf-8")
        tags = [entry.strip() for m in re.finditer(r"\\lean\{([^}]+)\}", tex) for entry in m.group(1).split(",")]
        self.assertTrue(tags, "Expected at least one \\lean{...} tag in blueprint/src/content.tex")
        decls = collect_qualified_lean_declarations([ROOT_LEAN, *sorted(SRC_DIR.rglob("*.lean"))])
        missing = [tag for tag in tags if tag not in decls]
        self.assertEqual(missing, [], f"Unresolved blueprint \\lean tags: {missing}")

    def test_pinned_toolchain_and_manifest(self):
        toolchain = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(toolchain, "leanprover/lean4:v4.34.0")
        manifest = json.loads((LEAN_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest.get("name"), "Mathematics212")
        mathlib = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
        self.assertEqual(len(mathlib), 1)
        self.assertEqual(mathlib[0].get("rev"), "5ed2965256430c3649e86755f9576b54eca72435")

    def test_markdown_relative_links_resolve(self):
        md_files = [
            README_MD,
            *sorted((ROOT / "docs").glob("*.md")),
            *sorted((ROOT / "legacy").rglob("*.md")),
        ]
        for md in md_files:
            content = md.read_text(encoding="utf-8")
            for target in re.findall(r"\[[^\]]+\]\(([^)\s]+)\)", content):
                if target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                rel = target.split("#", 1)[0]
                if not rel:
                    continue
                resolved = (md.parent / rel).resolve()
                self.assertTrue(resolved.exists(), f"Broken relative link {target!r} in {md.relative_to(ROOT)}")


if __name__ == "__main__":
    unittest.main()
