"""Build the manuscript and interactive guide in a fresh temporary directory."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from lxml import html
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parent


def check_links(web):
    """Check HTML, pop-up notes and line targets generated on demand by the explorer."""
    docs = {name:html.fromstring(((web/name) if (web/name).exists() else
                (ROOT/name)).read_text()) for name in ("index.html","letter.html","lean.html")}
    anchors = {}
    links = []
    for name, doc in docs.items():
        ids = doc.xpath("//*[@id]/@id")
        if len(set(ids))!=len(ids):
            raise ValueError(f"Duplicate anchor in {name}")
        anchors[name] = set(ids)
        links.extend((name,s) for s in doc.xpath("//@href|//@src"))
    for unit in docs["lean.html"].xpath("//details[@class='module']"):
        module = unit.get("id")
        src = (ROOT/"lean"/"KerrGaps"/(module+".lean")).read_text()
        if unit.xpath(".//pre/code")[0].text_content()!=src:
            raise ValueError(f"Source mismatch in {module}")
        anchors["lean.html"].update(f"{module}-L{i}" for i in range(1,len(src.splitlines())+1))
        links.extend(("lean.html","#"+s) for s in unit.xpath(".//option/@value") if s)
    notes = json.loads(docs["letter.html"].get_element_by_id("explanations").text)
    for key, row in notes.items():
        links.append(("letter.html","#"+key))
        if row["direct"] or row["module"]:
            target = row["direct"][0] if row["direct"] else row["module"]
            links.append(("letter.html","lean.html#"+target))
        if row["calc"]:
            links.append(("letter.html","checks/"+row["calc"]+".py"))
        if row["next"]:
            links.append(("letter.html","#"+row["next"][0]))
    links.extend(("letter.html","#"+v) for v in docs["letter.html"].xpath("//select[@id='jump']/option/@value"))
    for name, link in links:
        if link.startswith(("https://","mailto:")):
            continue
        file,_,anchor = link.partition("#")
        file = file or name
        if not ((ROOT/file).is_file() or (web/file).is_file()):
            raise ValueError(f"Missing file in {name} at {link}")
        if anchor and anchor not in anchors.get(file,()):
            raise ValueError(f"Missing target in {name} at {link}")
    print("Checked the three guide pages, paper notes, local links and Lean source lines.")


def guide(temp, paper):
    sys.path.insert(0,str(ROOT/"guide"))
    import explorer
    import models
    import reader
    web = temp/"web"
    (web/"guide").mkdir(parents=True)
    (web/"letter.html").write_text(reader.render((paper/"article.aux").read_text()))
    reader.images(web/"guide",paper)
    (web/"lean.html").write_text(explorer.build())
    (web/"guide"/"main-data.js").write_text(models.build())
    check_links(web)
    return [(f,ROOT/f.relative_to(web)) for f in sorted(web.rglob("*")) if f.is_file()]


def produce(temp, offline):
    paper = temp / "paper"
    paper.mkdir()
    (temp / "checks").mkdir()
    shutil.copyfile(ROOT/"checks"/"regular.py", temp/"checks"/"regular.py")
    for item in (ROOT/"paper").iterdir():
        if item.suffix in {".tex", ".bib", ".py"}:
            shutil.copyfile(item, paper/item.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798329600")
    subprocess.run([sys.executable, "-B", "figure.py"], check=True, cwd=paper, env=env)
    cmd = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
    if offline:
        cmd.append("--only-cached")
    subprocess.run(cmd+["article.tex"], check=True, cwd=paper, env=env)
    log = (paper/"article.log").read_text(errors="replace")
    bib = (paper/"article.blg").read_text(errors="replace")
    problems = [s for s in log.splitlines() if any(
        tag in s for tag in ("undefined", "Overfull", "multiply defined",
                             "Missing character", "Rerun to get"))]
    problems.extend(s for s in bib.splitlines() if s.startswith("Warning--")
                    and not s.startswith("Warning--jnrlst "))
    if problems:
        raise ValueError("\n".join(problems))
    pdf = paper/"article.pdf"
    with pdf.open("rb") as stream:
        r = PdfReader(stream)
        if r.metadata.author != "Jan Vorel" or "Kerr" not in r.metadata.title:
            raise ValueError("Check author and title in PDF metadata.")
        names = r.named_destinations
        links = 0
        for n,page in enumerate(r.pages,1):
            stream_data = page.get_contents()
            if stream_data is None or len(stream_data.get_data()) < 100:
                raise ValueError(f"Check typesetting on page {n}.")
            if "/Annots" not in page:
                continue
            for annot in page["/Annots"]:
                action = annot.get_object().get("/A", {})
                if action.get("/S") == "/GoTo":
                    if action["/D"] not in names:
                        raise ValueError(f"Broken PDF destination on page {n}.")
                    links += 1

        def bookmarks(entries):
            for entry in entries:
                if isinstance(entry, list):
                    yield from bookmarks(entry)
                else:
                    yield entry

        nav = list(bookmarks(r.outline))
        if not links or not nav or any(r.get_destination_page_number(m) is None for m in nav):
            raise ValueError("Check internal PDF navigation.")
        print(f"Checked {len(r.pages)} pages, {links} internal links and {len(nav)} bookmarks.")
    return [(pdf, ROOT/"Kerr-Gaps.pdf"), (paper/"profiles.pdf", ROOT/"paper"/"profiles.pdf")] + guide(temp,paper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use only cached TeX packages")
    parser.add_argument("--check", action="store_true",
                        help="compare rebuilt PDFs and web outputs without replacing files")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        outputs = produce(Path(work), opts.offline)
        for src,dst in outputs:
            if opts.check:
                if not dst.exists() or src.read_bytes()!=dst.read_bytes():
                    raise ValueError(f"Different or absent output at {dst}. Check the tool versions.")
                print(f"Identical rebuild of {dst.name}")
            else:
                shutil.copyfile(src,dst)
                print(f"Wrote {dst}")


if __name__ == "__main__":
    main()
