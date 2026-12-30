"""Build the allowlisted, tracker-free project website in build/pages."""
from pathlib import Path
import argparse
import html
import json
import re
import sys
import hashlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "tools"))
import privacy
REPO = "https://github.com/lean4arch/leansynth-community"
URL = "https://lean4arch.github.io/leansynth-community/"
PAPER = "https://openreview.net/forum?id=PnXhgZlxBZ"
PAGES = ROOT / "build/pages"
AUDIT = privacy.Audit()


def text(name):
    return (HERE / name).read_text(encoding="utf8")


def write(name, data):
    if isinstance(data, str):
        data = data.encode()
    AUDIT.scan(data)
    dest = PAGES / name
    dest.parent.mkdir(exist_ok=True, parents=True)
    dest.write_bytes(data)


def render(zh):
    readme = "README.zh-CN.md" if zh else "README.md"
    source = (ROOT / readme).read_bytes()
    if not privacy.reviewed_summary(readme, source):
        raise ValueError("Missing reviewed paper summary")
    bib = re.search(r"```bibtex\n(.*?)\n```", source.decode(), re.S)[1]
    title = " ".join(re.search(r"title\s*=\s*\{\{(.*?)\}\}", bib, re.S)[1].split())
    baseline = "Synopsys Design Compiler"
    if baseline not in title or b"DC-SS" not in source or b"25.4%" not in source:
        raise ValueError("Check paper metadata")
    page = text("index.html.in").replace("%%CIRCUIT%%", text("circuit.svg.in"))
    page = re.sub(r"\[\[(.*?)\|\|(.*?)\]\]", lambda m: m[2 if zh else 1], page)
    for key, value in {"P": "../" if zh else "./", "REPO": REPO, "HOME": URL,
                       "PAPER": PAPER, "TITLE": html.escape(title), "BIB": html.escape(bib),
                       "BASELINE": baseline + " (DC-SS)"}.items():
        page = page.replace("%%"+key+"%%", value)
    if "[[" in page or re.search("%%[A-Z]+%%", page):
        raise ValueError("Unexpanded template")
    write("zh/index.html" if zh else "index.html", page)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default="pages", help="Fresh output subdirectory inside build")
    parser.add_argument("--preview", action="store_true", help="Allow missing media during production")
    args = parser.parse_args()
    preview = args.preview
    global PAGES
    if not re.fullmatch("[A-Za-z0-9_-]+", args.out):
        raise ValueError("Choose a plain output name")
    PAGES = ROOT / "build" / args.out
    if PAGES.exists() and not preview:
        raise ValueError("Choose a fresh output with --out")
    if not preview:
        for line in text("reviewed.sha256").splitlines():
            expected, filename = line.split("  ", 1)
            if hashlib.sha256((HERE / filename).read_bytes()).hexdigest() != expected:
                raise ValueError("Review changed public material before publishing")
    if (ROOT / "VERSION").read_text().strip() != "1.8.0":
        raise ValueError("Review version before publishing")
    render(False)
    render(True)
    for name in ["logo.svg", "workspace.png", "workspace.zh-CN.png", "adp.svg", "adp.zh-CN.svg",
                 "rtl.svg", "rtl.zh-CN.svg"]:
        src = ROOT / "docs/assets" / name
        AUDIT.member("docs/assets/"+name, src.read_bytes())
        write(name, src.read_bytes())
    for name in ("style.css", "app.js", "vendor/pretext.js", "vendor/pretext.LICENSE", "../examples/lab.py"):
        write(Path(name).name, (HERE / name).read_bytes())
    for kind, count in [("adder", 131072), ("epfl", 2048), ("pareto", 4096)]:
        name = kind + ".json"
        data = (HERE / "data" / name).read_bytes()
        AUDIT.member(name, data)
        fields = json.loads(data)
        if (fields["vectors"], fields["experiment"], fields["version"]) != (count, kind, "1.8.0"):
            raise ValueError(name)
        write(name, data)
    if not preview:
        for name in ["leansynth.mp4", "poster.jpg", "en.vtt", "zh.vtt"]:
            write(name, (HERE / "media" / name).read_bytes())
    write(".nojekyll", "")
    write("robots.txt", "User-agent: *\nAllow: /\nSitemap: "+URL+"sitemap.xml\n")
    write("sitemap.xml", '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'+
          "".join("<url><loc>"+URL+p+"</loc></url>" for p in ["", "zh/"])+"</urlset>")
    for item in PAGES.rglob("*.html"):
        for link in re.findall(r'(?:href|src)="([^"]*)"', item.read_text("utf8")):
            if link.startswith(("https:", "#")):
                continue
            dest = (item.parent / link).resolve()
            if not dest.is_relative_to(PAGES) or not dest.exists():
                if not (preview and dest.suffix in (".jpg", ".mp4", ".vtt")):
                    raise ValueError("Missing asset "+link)
    print("Public files built in", PAGES.relative_to(ROOT))


if __name__ == "__main__":
    main()
