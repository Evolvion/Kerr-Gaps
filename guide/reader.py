"""Build the offline HTML edition from article.tex and its actual LaTeX labels."""
from hashlib import sha256
from html import escape as esc
import io
import json
from pathlib import Path
import re
import subprocess as sp
from lxml import html

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = ROOT / "paper"
TEX = (PAPER / "article.tex").read_text()
TEX = re.sub(r"\\input\{([^}]+)\}", lambda m:(PAPER/(m[1]+".tex")).read_text(), TEX)
BIB = (PAPER / "refs.bib").read_text()
TITLE = re.search(r"\\title\{(.*?)\}", TEX)[1]
NAME = re.search(r"\\author\{(.*?)\}", TEX)[1]
EMAIL = re.search(r"\\email\{(.*?)\}", TEX)[1]
DATE = re.search(r"\\date\{(.*?)\}", TEX)[1]
LABEL = r"\\label\{([^}]+)\}"
NOTES = {}
for entry in (HERE/"reader-notes.txt").read_text().splitlines():
    if not entry or entry.startswith("#"):
        continue
    anchor, title, note = entry.split("|")
    if anchor in NOTES:
        raise ValueError(f"duplicate note {anchor}")
    NOTES[anchor] = (title, note)

# The links identify related checks. They do not label a whole section as formalized.
MODULES = {
    "HartleHistory": "abstract sec-start eq-defs eq-resp-cap",
    "HartleBounds": "eq-q-joint eq-quad-result eq-quad-f thm-spin",
    "HartleTable": "thm-main eq-q-headline tab-result",
    "HartleDensity": "sec-classes",
    "HartleDominant": "eq-quad-dec sec-energy",
    "HartleRigidity": "thm-rigidity sec-rigid-q",
    "HartleMagnetic": "eq-resp-H eq-resp-lp eq-resp-dn",
    "Reduction": "sec-response eq-resp-tov eq-resp-geom eq-resp-A eq-resp-b eq-resp-flow",
    "Vacuum": "eq-resp-vac eq-resp-basis eq-resp-read eq-resp-q eq-resp-far eq-resp-bh",
    "Inertia": "eq-resp-inertia eq-inertia-simple",
    "Axial": "sec-comparison eq-arc-delta eq-arc-system eq-arc-gap eq-arc-hk eq-contact-square",
    "Ceiling": "eq-ceiling-sign eq-arc-inner",
    "Bounds": "sec-fixed-compactness eq-arc-fixed eq-arc-turn",
    "Upper": "sec-upper-inertia eq-upper-ode eq-upper-inertia",
    "RatioBridgeBound": "sec-ratio-join eq-ratio-sharp",
    "RatioFlow": "eq-ratio-flow eq-ratio-vac",
    "Coupling": "eq-ratio-b eq-ratio-core eq-ratio-coupling",
    "RatioRates": "eq-ratio-rate-i eq-ratio-rate-L",
    "Projection": "sec-quad eq-quad-Hartle eq-quad-data eq-quad-raw eq-quad-proj eq-quad-flow",
    "Region": "eq-quad-bounded eq-quad-linear",
    "SourceDomain": "eq-quad-box eq-quad-ranges",
    "Legendre": "eq-quad-legendre",
    "Matching": "eq-quad-level eq-quad-match",
    "SpinSources": "eq-quad-gap eq-quad-outer eq-quad-f-level sec-quad-f",
    "SourceChecks": "sec-quad-sign",
    "SharpExterior": "sec-quad-outer",
    "SharpJoin": "sec-quad-inner eq-quad-sharp",
    "SharpModel": "eq-quad-inner-box eq-quad-inner-level",
    "SharpGridTransfer": "eq-quad-inner-rate",
    "UniformReference": "eq-quad-core",
    "RigidityTail": "eq-rigid-q-rate eq-rigid-q-integral",
    "UniformDigits": "sec-values",
    "PressureExact": "sec-dec-check",
}

TARGETS = {
    "thm-spin":"HartleBounds fluid",
    "thm-main":"HartleTable table",
    "thm-rigidity":"HartleRigidity rigidity",
    "eq-q-headline":"HartleBounds ordered",
    "eq-q-joint":"HartleBounds fluid",
    "eq-i-headline":"UniformDigits inertia",
    "tab-result":"HartleTable table",
    "eq-resp-A":"HartleHistory pressure_identity",
    "eq-resp-tov":"Reduction Phase",
    "eq-resp-b":"Reduction b",
    "eq-resp-flow":"Reduction Phase.evolution",
    "eq-resp-inertia":"Vacuum inertia_dipole",
    "eq-resp-read":"Vacuum readout_combination",
    "eq-arc-gap":"Axial gap_identity",
    "eq-contact-square":"Axial contact_square",
    "eq-ceiling-sign":"Axial ceiling_transport",
    "eq-inertia-simple":"Inertia scaled_two",
    "eq-quad-gap":"SpinSources joint_sign",
    "eq-quad-f-level":"SpinSources unrestricted_sign",
    "eq-quad-outer":"SpinSources outer",
    "eq-quad-legendre":"Legendre basis",
    "eq-rigid-q-integral":"RigidityTail cumulative",
    "eq-ratio-sharp":"UniformDigits ratio",
    "eq-quad-result":"HartleBounds fluid",
    "eq-quad-Hartle":"Projection Hartle",
    "eq-quad-data":"Projection Hartle.homogeneous_shift",
    "eq-quad-raw":"Projection Hartle.DB₂",
    "eq-quad-proj":"Projection Hartle.DF",
    "eq-quad-flow":"Projection Hartle.flow",
    "eq-quad-match":"HartleBounds surface_eq",
    "eq-quad-sharp":"HartleBounds ordered",
    "eq-quad-f":"HartleBounds fluid",
    "eq-quad-dec":"HartleDominant dominant_energy",
}

def lean_target(key):
    if key not in TARGETS:
        return None
    module, decl = TARGETS[key].split()
    code = (ROOT / "lean" / "KerrGaps" / (module+".lean")).read_text().splitlines()
    line, = [i for i, row in enumerate(code, 1)
             if re.match(r"^(?:theorem|lemma|def|structure) "+re.escape(decl)+r"(?=\s|$)", row)]
    return [module+"-L"+str(line), decl]


FILES = {
    "regular": "fig-profiles eq-arc-core",
    "enclose": "tab-result sec-values eq-i-headline eq-free-arc eq-free-radii eq-inertia-free tab-shell",
    "response_algebra": "eq-resp-flow eq-contact-square eq-ceiling-sign eq-free-root",
    "ratio": "sec-free-ratio eq-ratio-free eq-ratio-poly",
    "quad_algebra": "eq-quad-Hartle eq-quad-data eq-quad-raw eq-quad-proj eq-quad-flow eq-quad-match",
    "quad_sign": "eq-quad-gap eq-q-joint sec-quad-sign eq-quad-result",
    "sharp_outer": "sec-quad-outer eq-quad-outer",
    "sharp_inner": "sec-quad-inner eq-quad-sharp eq-quad-inner-box eq-quad-inner-level eq-quad-inner-rate",
    "near_f": "eq-quad-f eq-quad-f-level sec-quad-f",
    "trial": "eq-trial sec-trial",
    "energy": "eq-quad-dec sec-energy sec-dec-check",
    "selection": "eq-qstart eq-columns sec-variation",
}

FOLLOW = {
    "abstract":("thm-spin","Start with Theorem 1"),
    "thm-spin":("eq-quad-gap","See the sign test"),
    "eq-q-headline":("eq-quad-sharp","Follow the sharp comparison"),
    "eq-q-joint":("eq-quad-match","Match to the exterior"),
    "thm-main":("eq-contact-square","Where the square enters"),
    "thm-rigidity":("eq-rigid-q-integral","See the tail estimate"),
    "tab-result":("fig-profiles","Compare the limiting profiles"),
    "eq-resp-A":("eq-quad-gap","Find the pressure factor"),
    "eq-quad-data":("eq-quad-proj","Remove the local density"),
    "eq-quad-gap":("eq-quad-match","Read the surface value"),
    "eq-quad-sharp":("eq-ratio-coupling","Trace the inertia constraint"),
    "eq-quad-f":("eq-trial","Inspect the trial family"),
    "eq-quad-dec":("sec-dec-check","Check the pressure ceiling"),
}

FIGURES = {"profiles":"At fixed mass the spin excess of a uniform sphere falls towards 2.1242%. "
            "Without density ordering the three response minima select distinct mass profiles."}


def require(test, note):
    if not test:
        raise ValueError(note)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc", "-f", source, "-t", target, "--wrap=none", *opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:1500])
    return job.stdout


def header(page, title, stylesheet="reader"):
    base = (ROOT / "index.html").read_text()
    mast = re.search(r'<a class="tg-skip".*?</header>', base, re.S)[0]
    mast = mast.replace(f'href="{page}.html"', f'href="{page}.html" aria-current="page"')
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="author" content="{esc(NAME)}">
<meta name="referrer" content="no-referrer">
<title>{esc(title)} · {esc(NAME)}</title>
<link rel="stylesheet" href="guide/main.css"><link rel="stylesheet" href="guide/{stylesheet}.css">
<script defer src="guide/{stylesheet}.js"></script>
</head><body class="reading">{mast}
"""


def references(cited):
    records = {row["id"]: row for row in json.loads(pandoc(BIB, "biblatex", "csljson"))}
    require(set(records) == set(cited), "Uncited or missing reference")
    out = []
    for key, n in sorted(cited.items(), key=lambda p: p[1]):
        rec = records[key]
        authors = []
        for author in rec["author"]:
            name = author.get("literal") or " ".join(
                author.get(k, "") for k in ("given", "family")).strip()
            authors.append(name)
        author = ", ".join(authors).replace(", others", " et al.")
        journal = " ".join(str(x) for x in (rec.get("container-title"), rec.get("volume"),
                         rec.get("page", "").replace("-", "–")) if x)
        if key in ("PaperI", "PaperII", "PaperIII"):
            bibentry = next(line for line in BIB.splitlines() if line.startswith("@misc{"+key+","))
            url = re.search(r"\\href\{(https://[^}]+)\}", bibentry)[1]
            journal = "Zenodo preprint "+url.rsplit(".",1)[-1]
        else:
            url = "https://doi.org/"+rec["DOI"]
        year = rec["issued"]["date-parts"][0][0]
        extra = ""
        if key == "PaperIII":
            code = re.search(r"\\href\{(https://github.com/[^}]+)\}", bibentry)[1]
            extra = f' · <a href="{esc(code)}">Verification files at {esc(code.split("/")[-1][:7])}</a>'
        title = esc(rec["title"]).replace("$2m/r$", "2<i>m</i>/<i>r</i>")
        out.append(f'<li id="ref-{n}">{esc(author)} ({year}). '
                   f'<a href="{esc(url)}">{title}</a>. {esc(journal)}{extra}</li>')
    return '<section id="references"><h2>References</h2><ol>'+"\n".join(out)+'</ol></section>'


def anchor(label):
    return label.replace(":", "-")


class Renderer:
    def __init__(self, aux):
        self.labels = {key: (number.replace(r"\,", " "), page)
                       for key, number, page in re.findall(
                           r"\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", aux)}
        self.cited = {k:int(n) for k,n in re.findall(r"\\bibcite\{([^}]+)\}\{\{(\d+)\}", aux)}
        self.units, self.links, self.toc, self.menu, self.data = [], [], [], [], {}
        self.used, self.targets = set(), set()
        self.section = self.topic = "abstract"
        self.heading = "Abstract"
        self.number = "Summary"
        self.eqs = self.sub = self.par = 0

    def protect(self, link):
        self.links.append(link)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def cite(self, m):
        out = []
        for item in m[1].split(","):
            n = self.cited[item]
            out.append(f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>')
        return self.protect('<span class="citation">['+", ".join(out)+']</span>')

    def unit(self, source):
        def link(m):
            name = m[1]
            return self.protect(f'<a href="#{anchor(name)}">{esc(self.labels[name][0])}</a>')
        source = re.sub(LABEL, "", source)
        source = source.replace(r"\hfill\rule{4pt}{4pt}", self.protect("∎")
                                if r"\hfill\rule{4pt}{4pt}" in source else "")
        source = source.replace(r"\nonumber", "").replace(r"\hspace{22mm}", "")
        source = re.sub(r"\\setlength\{\\arraycolsep\}\{\d+pt\}", "", source)
        source = re.sub(r"\\eqref\{([^}]+)\}", r"(\\ref{\1})", source)
        source = re.sub(r"\\ref\{([^}]+)\}", link, source)
        source = re.sub(r"\\cite\{([^}]+)\}", self.cite, source)
        source = re.sub(r"\\rm ([a-zA-Z]+)", r"\\mathrm{\1}", source)
        def file_link(m):
            name = m[1].replace(r"\_", "_")
            path = {"lean/":"lean/README.md", "verify.py":"verify.py",
                    "checks/":"https://github.com/Evolvion/Kerr-Gaps/tree/main/checks"}.get(name, "checks/"+name)
            require(path.startswith("https://") or (ROOT/path).is_file(), "Missing file "+name)
            return self.protect(f'<a href="{esc(path)}"><code>{esc(name)}</code></a>')
        source = re.sub(r"\\texttt\{([^}]+)\}", file_link, source)
        self.units.append(source.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self, doc):
        marker = "ZZFIELDBREAKZZ"
        tex = "\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        output = pandoc(tex+"\n\\end{document}", "latex", "html5", "--math-method=mathml")
        parts = output.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units), "A field was lost during typesetting")
        cooked = []
        for part, raw in zip(parts, self.units):
            txt = part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:65]} / {txt[:140]}")
            require(txt.count('<math display="inline"') == raw.count("$")//2, "Inline math "+raw[:85])
            require('class="math ' not in txt and "data-reference=" not in txt, "Unconverted "+raw)
            txt = txt[3:-4].replace("<mtable>", '<mtable displaystyle="true">')
            txt = re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            def protect_inline(m):
                # Long inline math can extend past a phone's right edge.
                formula = m[0]
                visible = re.sub("<[^>]+>", "", formula.split("<annotation",1)[0])
                if len(visible)>14:
                    return '<span class="inline-math">'+formula+'</span>'
                return formula
            cooked.append(re.sub(r'<math display="inline".*?</math>', protect_inline, txt, flags=re.S))
        return re.sub(r"ZZUNIT(\d+)ZZ", lambda m:cooked[int(m[1])], doc)

    def table(self, src):
        raw = src.replace("{tabular*}", "{tabular}").split(r"\begin{tabular}", 1)[1].split("\n",1)[1].split(r"\end{tabular}")[0]
        raw = raw.replace(r"\hline", "")
        rows = [r.strip().split("&") for r in raw.split(r"\\") if r.strip()]
        columns = len(rows[0])
        items = []
        for i,row in enumerate(rows):
            if len(row) == 1:
                items.append(f'<tr class="subline"><td colspan="{columns}">{self.unit(row[0])}</td></tr>')
            else:
                require(len(row)==columns, "Table entry "+str(row))
                cells = [f'<th scope="col">{self.unit(t)}</th>' if not i else
                         f'<td>{self.unit(t)}</td>' for t in row]
                items.append("<tr>"+"".join(cells)+"</tr>")
        return ('<div class="table" tabindex="0"><table><thead>'+items[0]+'</thead><tbody>'
                +"".join(items[1:])+'</tbody></table></div>')

    def new_section(self, text):
        title = re.sub(LABEL, "", text).strip().split("{",1)[1][:-1]
        label = re.search(LABEL,text)
        if text.startswith(r"\section"):
            self.section = self.topic = anchor(label[1])
            n = self.labels[label[1]][0]
            isapp = self.section=="sec-values"
            self.number = ("Appendix " if isapp else "Section ")+n
            self.sub = self.par = 0
            self.toc.append((self.section,n,NOTES[self.section][0]))
            self.menu.append((self.section, self.number+" · "+title))
            self.heading = title
            return (f'<h2 id="{self.section}"><span>{self.number}</span>{esc(title)}</h2>')
        self.sub += 1
        self.topic = anchor(label[1]) if label else self.section
        self.heading = title
        slug = self.topic if label else f"{self.section}-sub{self.sub}"
        self.menu.append((slug,"　"+title))
        return f'<h3 id="{slug}">{esc(title)}</h3>'

    def passage(self, src):
        label = re.search(LABEL,src)
        which = anchor(label[1]) if label else None
        page = self.labels[label[1]][1] if label else None
        category = "prose"
        if src.startswith(r"\begin{figure*}"):
            number = self.labels[label[1]][0]
            name = re.search(r"\\includegraphics.*?\{(\w+)\.pdf\}",src)[1]
            caption = re.search(r"\\caption\{(.*)\}\s*\\label", src, re.S)[1]
            loc = f"Figure {number}"
            content = (f'<figure><img src="guide/reader-{name}.png" alt="{esc(FIGURES[name])}">'
                       f'<figcaption><strong>{loc}.</strong> {self.unit(caption)}</figcaption></figure>')
            category = "chart"
        elif src.startswith(r"\begin{table}"):
            loc = "Table "+self.labels[label[1]][0]
            caption = re.search(r"\\caption\{(.*)\}\s*\\label", src, re.S)[1]
            content = f"<p><strong>{loc}.</strong> {self.unit(caption)}</p>"+self.table(src)
            category = "chart"
        elif src.startswith(r"\begin{center}"):
            which = "calculation-files"
            loc = "Table · "+self.heading
            content = self.table(src)
        elif src.startswith((r"\begin{equation}", r"\begin{align", r"\[")):
            number = self.labels[label[1]][0] if label else ""
            require(not (src.startswith((r"\begin{equation}", r"\begin{align}")) and not number),
                    "Missing equation label")
            self.eqs += bool(number)
            loc = f"Equation ({number})" if number else "Formula · "+self.heading
            counter = f'<span class="num">({number})</span>' if number else ""
            content = (f'<div class="formula"><div class="display" tabindex="0" role="group" '
                       f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category = "equation"
        else:
            thm = re.match(r"\\begin\{theorem\}\[([^\]]+)\]\\label\{[^}]+\}",src)
            require(not label or thm, "Unprocessed label "+str(label))
            if thm:
                category = "claim"
                loc = "Theorem "+self.labels[label[1]][0]
                self.menu.append((which, "　"+loc+" · "+thm[1]))
                src = r"\textbf{"+loc+" ("+thm[1]+").} "+src[thm.end():]
            elif self.section=="abstract":
                which = "abstract"
                category = "summary"
                loc, page = "Abstract", "1"
            else:
                self.par+=1
                loc = self.number+" · Passage "+str(self.par)
            src = re.sub(r"\\paragraph\*?\{(.*?)\}", r"\\textbf{\1} ", src)
            content = "<p>"+self.unit(src)+"</p>"
        if not which:
            which = "p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            original = which
            i = 1
            while which in self.data:
                i += 1
                which = f"{original}-{i}"
        require(which not in self.data,"Duplicate anchor "+which)
        if which.startswith(("eq-","thm-","tab-","fig-")):
            require(which in NOTES, "No explanation for "+which)
        key = which if which in NOTES else self.topic
        title, note = NOTES[key]
        self.used.add(key)
        lean = next((name for name,ids in MODULES.items() if key in ids.split()),None)
        script = next((name for name,ids in FILES.items() if key in ids.split()),None)
        follow = FOLLOW.get(key)
        row = dict(id=which, label=loc, topic=self.heading, title=title, note=note,
                   section=self.section, module=lean, direct=lean_target(which), calc=script, next=follow, page=page)
        self.data[which] = row
        return (f'<div id="{which}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        abstract = TEX.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].strip()
        paper = TEX.split(r"\maketitle")[1].split(r"\raggedright")[0]
        paper = paper.replace(r"\end{theorem}", "\n")
        # Give each labeled row a stable target when a display has two numbers.
        paper = paper.replace(r"\label{eq:ratio-rate-L}\\",
                              r"\label{eq:ratio-rate-L}\end{align}"+"\n"+r"\begin{align}")
        chunks = [self.passage(abstract)]
        tokens = (r"\\(?:section|subsection)\{[^\n]*\}(?:\s*\\label\{[^}]+\})?"
                  r"|\\begin\{(equation|align\*?|figure\*|table|center)\}.*?\\end\{\1\}|\\\[.*?\\\]|\\appendix")
        def prose(raw):
            for par in re.split(r"\n\s*\n", raw.strip()):
                if par.strip():
                    chunks.append(self.passage(par.strip()))
        end = 0
        for match in re.finditer(tokens,paper,re.S):
            prose(paper[end:match.start()])
            text = match[0]
            if text.startswith((r"\section", r"\subsection")):
                chunks.append(self.new_section(text))
            elif text != r"\appendix":
                chunks.append(self.passage(text))
            end = match.end()
        prose(paper[end:])
        require(set(NOTES)-self.used <= {s for s,_,_ in self.toc}, "Missing notes "+str(set(NOTES)-self.used))
        require(set(TARGETS) <= self.data.keys(), "Missing target "+str(set(TARGETS)-self.data.keys()))
        require(self.eqs==len([k for k in self.labels if k.startswith("eq:")]), "Lost equation")
        return self.mathml("\n".join(chunks))+"\n"+references(self.cited)


def images(destination, paper=PAPER):
    import pypdfium2 as pdfium
    for name in FIGURES:
        doc = pdfium.PdfDocument(paper/f"{name}.pdf")
        img = doc[0].render(scale=5).to_pil()
        buf = io.BytesIO()
        img.save(buf, format="PNG", optimize=True)
        (destination/f"reader-{name}.png").write_bytes(buf.getvalue())
        doc.close()


def render(aux):
    reader = Renderer(aux)
    body = reader.body()
    toc = '<a href="#abstract">Abstract</a>'+''.join(
        f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in reader.toc)
    toc += '<a href="#references">References</a>'
    menu = ''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in reader.menu)
    template = (HERE/"reader.template").read_text()
    values = {"HEADER":header("letter",TITLE), "BODY":body, "TITLE":esc(TITLE),
              "NAME":esc(NAME), "DATE":esc(DATE), "EMAIL":esc(EMAIL),
              "TOC":toc, "MENU":menu, "COUNT":str(reader.eqs),
              "MAP": json.dumps(reader.data, ensure_ascii=False, separators=(",",":")).replace("<",r"\u003c")}
    for key, thing in values.items():
        template = template.replace("@@"+key+"@@",thing)
    tree = html.fromstring(template)
    ids = tree.xpath("//*[@id]/@id")
    require(len(ids)==len(set(ids)), "Repeated ID")
    for href in tree.xpath("//a/@href"):
        if href.startswith("#"):
            require(href[1:] in ids, "Unresolved internal link "+href)
    for k in ("ZZLINK","ZZUNIT","@@",r"\eqref",r"\nonumber","<merror"):
        require(k not in template, "Unresolved typesetting "+k)
    print(f"HTML paper: {len(reader.data)} passages, {reader.eqs} equations, {len(reader.cited)} references.")
    return template
