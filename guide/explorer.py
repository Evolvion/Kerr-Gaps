"""Build a searchable static library from this paper's Lean source tree."""
from pathlib import Path
from html import escape as esc
import re
from reader import ROOT, header

LEAN = ROOT / "lean"
SRC = LEAN / "KerrGaps"
FIRST = ("HartleHistory", "HartleBounds", "HartleDominant", "HartleDensity",
         "HartleTable", "HartleInfima", "HartleRigidity", "HartlePair",
         "HartleMagnetic", "UniformDigits", "MagneticDigits", "Projection")
# A paper link identifies the context of a module. The scope of each theorem
# is determined by its actual Lean statement, including the section variables.
CONTEXT = {
    "HartleHistory":"sec-classes", "HartleDensity":"sec-classes",
    "HartleTable":"tab-result", "HartleBounds":"thm-spin",
    "HartleDominant":"eq-quad-dec", "HartlePressure":"sec-energy",
    "HartleBarrier":"sec-dec-check", "HartleRigidity":"sec-rigid-q",
    "HartlePair":"thm-rigidity", "HartleMagnetic":"sec-rigid-q",
    "HartleInfima":"tab-result", "UniformDigits":"sec-values",
    "MagneticDigits":"sec-values", "Reduction":"eq-resp-flow",
    "Projection":"eq-quad-data", "StellarBounds":"thm-spin",
    "Matching":"eq-quad-match", "Vacuum":"eq-resp-read",
    "Core":"eq-ratio-core", "Coupling":"eq-ratio-coupling",
    "Upper":"sec-upper-inertia", "Axial":"eq-contact-square",
    "Bounds":"thm-main", "Quadrupole":"sec-quad", "Inertia":"sec-upper-inertia",
    "InertiaKerr":"eq-resp-inertia", "SharpJoin":"sec-quad-inner",
    "Ceiling":"eq-ceiling-sign", "Comparison":"sec-comparison",
    "Join":"sec-quad-inner", "Region":"eq-quad-ranges",
}
GROUPS = {
    "Hartle":"sec-quad", "SharpExterior":"sec-quad-outer", "Sharp":"sec-quad-inner",
    "Pressure":"sec-dec-check", "Magnetic":"thm-main", "Ratio":"sec-ratio-join",
    "Rigidity":"sec-rigid-q", "Spin":"sec-quad", "Legendre":"eq-quad-legendre",
    "Uniform":"sec-quad-inner", "Source":"sec-quad-sign",
    "Band":"sec-values", "Bernstein":"sec-values", "Orthant":"sec-quad-sign",
}
DECL = re.compile(r"^(?:(?:noncomputable|protected|private|partial|unsafe) )*"
                  r"(theorem|lemma|structure|def|abbrev|inductive|class)\s+([^\s(:{]+)")


def unit(name, n):
    anchor = CONTEXT.get(name) or next(v for k,v in GROUPS.items() if name.startswith(k))
    source = (SRC/f"{name}.lean").read_text()
    title, doc = re.search(r"/-!\s*# ([^\n]+)\n(.*?)-/",source,re.S).groups()
    lead = " ".join(doc.strip().split("\n\n")[0].split())
    imports = re.findall(r"^import KerrGaps\.(\w+)", source, re.M)
    refs = " ".join(f'<a href="#{ref}">{ref}</a>' for ref in imports)
    if refs:
        refs = '<span class="edges">Imports '+refs+'</span>'
    declarations = [(m[2],m[1],f"{name}-L{i}")
                    for i,line in enumerate(source.splitlines(),1) if (m:=DECL.match(line))]
    options = "".join(f'<option value="{target}">{esc(key)}</option>'
                      for key,_,target in declarations)
    block = f"""<details class="module" id="{name}">
<summary><span class="num">{n:03d}</span><div><h3>{esc(title)}</h3><span>{name}.lean</span></div><i aria-hidden="true"></i></summary>
<div class="inside">
<p>{esc(lead)}</p>
<div class="source-links"><a href="letter.html#{anchor}">Read in the paper ↗</a>
<a href="lean/KerrGaps/{name}.lean">Source file</a>{refs}</div>
<div class="code-tools"><select aria-label="Find a declaration in {name}"><option value="">Go to a declaration…</option>{options}</select>
<button class="copy" type="button">Copy source</button></div>
<pre tabindex="0" aria-label="{name} source"><code>{esc(source, quote=False)}</code></pre>
</div></details>"""
    return block, declarations


def build():
    files = {f.stem for f in SRC.glob("*.lean")}
    blocks, lookup = [], {}
    for n, name in enumerate([*FIRST, *sorted(files-set(FIRST))],1):
        block, declarations = unit(name,n)
        blocks.append(block)
        lookup[name] = declarations

    def link(module, decl, title=None):
        target, = [line for key,_,line in lookup[module] if key==decl]
        return f'<a href="#{target}">{esc(title or decl)}</a>'

    statements = sum(kind in ("theorem","lemma") for dec in lookup.values() for _,kind,_ in dec)
    version = (LEAN/"lean-toolchain").read_text().strip().split(":v")[-1]
    result = header("lean","Lean proof explorer","explorer") + f"""
<main id="content" class="explorer" tabindex="-1">
<section class="hero">
<div><p class="eyebrow">Proof explorer · Lean {esc(version)}</p>
<h1>What did Lean <em>check?</em></h1></div>
<p>Trace the claims from the stellar equations to the surface measurements. Each link opens the exact source line. This page displays the proof. To run it, <a href="#replay">replay the library locally</a>.</p>
</section>
<section class="example" aria-labelledby="example-title">
<div class="formula-block">
<p class="eyebrow">Worked example · Theorem 1</p>
<h2 id="example-title">The quadrupole gap</h2>
<div class="bound" aria-label="Q bar minus one exceeds Lambda two divided by I bar squared plus nine over two thousand">
<span>Q̄ − 1 &gt;</span><span class="fraction"><span>Λ<sub>2</sub></span><span>Ī²</span></span>
<span>+</span><span class="fraction"><span>9</span><span>2000</span></span></div>
<a href="letter.html#eq-q-joint">Read equation (3) in context →</a>
</div>
<ol>
<li><h3>Specify the star</h3><p>Start with {link("HartleHistory","Regular")}. Inspect the stellar equations, center limits, positivity and matching assumptions.</p></li>
<li><h3>Isolate the forced distortion</h3><p>The {link("Projection","Hartle.homogeneous_shift","projection identity")} removes the arbitrary homogeneous solution. The {link("SpinSources","joint_sign","source sign")} controls the resulting comparison.</p></li>
<li><h3>Read the quadrupole outside</h3><p>{link("HartleBounds","surface_eq")} identifies the observable. {link("HartleBounds","fluid")} yields the joint inequality and the separate strict lower bound of 1.0063.</p></li>
</ol>
</section>
<section class="scope" aria-label="Limits of verification">
<div><h2>Which extra assumptions matter?</h2>
<p>{link("HartleDensity","mean_order")} connects the density test to the running mean. {link("HartleTable","table")} proves six strict bounds in this class. {link("HartleInfima","infima")} and {link("HartleInfima","magnetic_infima")} require an approaching family of regular uniform stars.</p>
<p>The separate {link("HartleDominant","dominant_energy")} theorem uses pressure bounded by local energy density and gives Q̄ &gt; 1.05.</p></div>
<div><h2>What happens near the limit?</h2>
<p>For ordered stars approaching the spin bound, follow {link("HartleRigidity","rigidity")} for the mass, {link("HartlePair","Hartle.i_love","i_love")} for inertia and tide, and {link("HartleMagnetic","responses")} for both magnetic signs.</p>
<p>The stellar constructions, full all-multipole result, unrestricted infima and variations require separate review. See <a href="letter.html#sec-values">Appendix A</a> and the <a href="lean/README.md">scope of verification</a>.</p></div>
</section>
<section class="catalogue" id="modules" aria-labelledby="modules-title">
<div class="library-title"><div><p class="eyebrow">{len(blocks)} modules · {statements:,} named theorems and lemmas</p><h2 id="modules-title">Inspect the proof</h2></div>
<div class="search"><label for="query">Search files, definitions and theorems</label>
<input id="query" type="search" autocapitalize="off" autocomplete="off" spellcheck="false" placeholder="Try “rigidity” or “dominant_energy”"></div></div>
<noscript>Open any module to read the complete source. Enable JavaScript for search and line links.</noscript>
<p role="status" id="result" hidden></p>
<div id="matches" hidden></div>
<div id="modules-list">{"".join(blocks)}</div>
</section>
<section id="replay">
<div><p class="eyebrow">Reproduce the check</p><h2>Run Lean locally</h2>
<p>From the repository root, use Elan, Git and Python 3.11 or later. The first run downloads pinned dependencies. The <a href="lean/replay.py">replay script</a> builds the local library in a fresh directory, checks the axiom list and runs the kernel checker.</p></div>
<div><pre tabindex="0"><code id="commands">cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 -B replay.py</code></pre>
<div class="code-tools"><a href="lean/Audit.lean">Axiom audit</a><a href="lean/KerrGaps.lean">All imports</a><button type="button" class="copy">Copy commands</button></div></div>
</section>
<footer><a href="index.html">Explore the stars</a><a href="letter.html">Read the paper</a><a href="#content">Back to top ↑</a></footer>
</main><div role="status" class="toast" id="copy-status" hidden></div></body></html>"""
    print(f"Lean source explorer: {len(blocks)} modules, {statements} named theorems and lemmas.")
    return result
