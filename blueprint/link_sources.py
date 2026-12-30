"""Link blueprint references to the exact Lean source used for this build."""
import html
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev) (\w+)\b")
LINK = re.compile(r"\./find/#doc/(Mathematics212\.\w+)")


def link_sources(site: Path) -> None:
    names = set(re.findall(r"Mathematics212\.\w+", (ROOT / "blueprint/src/content.tex").read_text()))
    sources = site / "sources"
    sources.mkdir(exist_ok=True)
    links = {}
    for path in sorted((ROOT / "lean/Mathematics212").rglob("*.lean")):
        module = ".".join(path.relative_to(ROOT / "lean").with_suffix("").parts)
        lines = path.read_text().splitlines()
        for number, line in enumerate(lines, 1):
            match = DECL.match(line)
            if not match:
                continue
            name = "Mathematics212." + match[1]
            if name not in names:
                continue
            if name in links:
                raise ValueError(f"Ambiguous declaration {name}")
            links[name] = f"sources/{module}.html#L{number}"
        body = "\n".join(f'<span id="L{i}">{html.escape(line)}</span>' for i, line in enumerate(lines, 1))
        (sources / f"{module}.html").write_text(
            f'<!doctype html><meta charset="utf-8"><title>{module}</title>'
            '<style>body{margin:2rem}pre{line-height:1.5}span:target{background:#fff3bf;'
            'scroll-margin-top:5rem}</style><a href="../index.html">Blueprint</a>'
            f'<h2>{module}</h2><pre>{body}</pre>\n'
        )

    linked = set()
    for page in site.glob("*.html"):
        text = page.read_text()
        linked.update(LINK.findall(text))
        page.write_text(LINK.sub(lambda m: links[m[1]], text))
    if not linked or linked != names:
        raise ValueError(f"Unlinked declarations {sorted(names - linked)}")
    print(f"Linked {len(linked)} Lean declarations")


if __name__ == "__main__":
    link_sources(Path(sys.argv[1]))
