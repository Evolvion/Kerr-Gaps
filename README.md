# How close can a slowly rotating fluid star come to Kerr?

**Jan Vorel · Paper 4 · Research draft**

[Interactive guide](https://evolvion.github.io/Kerr-Gaps/) · [Annotated paper](https://evolvion.github.io/Kerr-Gaps/letter.html) · [Proof explorer](https://evolvion.github.io/Kerr-Gaps/lean.html) · [Paper PDF](Kerr-Gaps.pdf) · [LaTeX](paper/article.tex) · [Lean guide](lean/README.md)

Compare a uniformly rotating star and a Kerr black hole at the same mass and small angular momentum. At first order their exterior frame dragging agrees. At second order the mass quadrupole can distinguish them. The paper asks how small that difference can be.

Write $\bar Q=\lim_{\Omega\to0}(-MQ/J^2)$, so Kerr has $\bar Q=1$. The table summarizes the proposed results for regular, static, spherical, isotropic perfect-fluid backgrounds in four-dimensional general relativity. Section I A specifies the pressure, density, interface and matching assumptions.

| Matter restriction | Infimum of the excess $100(\bar Q-1)$ in percent | Key part of the proof |
|---|---:|---|
| Nonincreasing **mean** density, class $\mathcal B$ | $2.1242052548\ldots$ | The uniform sphere approaches this value as central pressure diverges. See Secs. IV and V E. |
| No density ordering, class $\mathcal F$ | Between $0.6300$ and $0.6374$ | Sections V F and V H give a lower comparison and a trial sequence. The exact infimum is open. |
| Pressure at most the local energy density, no density ordering required | At least $5$ | Each star has a strict excess greater than $5\%$. Section V G establishes a lower bound. Sharpness is open. |

**What the spin limit fixes.** In $\mathcal B$, every sequence with $\bar Q\to q_{\rm B}$ approaches the same $(\bar I,\Lambda_2,\bar Q)=(4.04578\ldots,0.0657497\ldots,1.02124\ldots)$ and the same two magnetic quadrupoles. [Section VI F](paper/rigidity_quad.tex) explains why higher multipoles can still diverge. This limiting result gives no one-percent error guarantee for ordinary stars.

The sharp limit in $\mathcal B$ requires unbounded central pressure along a sequence. The constructions in $\mathcal F$ allow density inversions. Neither determines the optimum for causal, radially stable stars. The paper treats leading slow rotation. It makes no claim about arbitrary spin.

## Explore the results

- [Compress a uniform sphere](https://evolvion.github.io/Kerr-Gaps/#simulator) and compare the quadrupole with Kerr. The slider follows 105 regular solutions from the numerical check used in Figure 1. Its final position shows the separately evaluated infinite-pressure limit.
- [Compare the mass profiles](https://evolvion.github.io/Kerr-Gaps/#shells) of three limiting configurations, then [follow the proof](https://evolvion.github.io/Kerr-Gaps/#proof) from the spin measurement to the stellar interior.
- [Read the paper](https://evolvion.github.io/Kerr-Gaps/letter.html) with explanations for all 83 numbered equations. Select a passage to see related source files, write a private note, export notes as Markdown or draft an email. Notes stay in browser storage when available. They enter an email only if explicitly inserted. The reader sends the message from their own email app.
- [Search the Lean library](https://evolvion.github.io/Kerr-Gaps/lean.html) and jump to a statement by name. See the [formal assumptions and replay instructions](lean/README.md) for what Lean checks.

To read offline, download the repository and open [index.html](index.html) in a modern browser with MathML support. Keep the directory structure intact. The website is static and needs no server, Python installation or Lean installation. The public links in exported notes refer to the GitHub Pages edition.

## Reading the argument

1. **Start on pp. 1–3.** Figure 1 and Table I distinguish a common limiting sphere from several different limiting mass profiles. Theorem 3 concerns mass as a function of $r/M$. A light atmosphere can change the surface radius.
2. **Follow one perturbation through a shell.** [Section II](paper/response.tex) removes the local energy density from the axial equations. [Section III](paper/comparison.tex) compares inertia and the two magnetic tidal responses using a square in the radial input. It also constructs the limiting profiles.
3. **Check the step that links rotation and tides.** [Section IV](paper/ratio.tex) constrains how far the tide can change when the inertia moves. [Section V](paper/quad.tex) removes the freely adjustable homogeneous solution from the rotational distortion. The remaining forced equation gives a positive contribution from each pressurized shell.
4. **Review what happens near equality.** The limiting arguments in [Sec. VI A–C](paper/rigidity.tex), [VI D](paper/q_selection.tex), [VI E](paper/variation.tex) and [VI F](paper/rigidity_quad.tex) are especially important for independent review. The calculation of a nonzero variation alone does not establish convergence of a sequence of stars.

## Reproduce the checks

Use Python 3.11 or later. Run the following in the directory containing this file.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py
```

The expected final line is `Passed 15 check scripts. Analytic arguments require separate review.` The groups are also available individually.

| Command | Scope |
|---|---|
| `python3 -B verify.py --only core` | Eight exact arithmetic and interval scripts using the standard library |
| `.venv/bin/python -B verify.py --only symbolic` | Six SymPy scripts for algebraic identities, polynomial degree checks and the variation calculation |
| `python3 -B verify.py --only stars` | Separate floating-point integration on five sequences and the uniform sphere at $C=3/8$ in Fig. 1(a), with step refinement |

### Where the numerical statements come from

| Claim | Files in [checks](checks/) |
|---|---|
| Axial responses, reference values, shell widths and uniform quadrupole | [enclose.py](checks/enclose.py), [response_algebra.py](checks/response_algebra.py) |
| The ratio in Sec. IV D | [ratio.py](checks/ratio.py) |
| Joint spin and tide inequality in Sec. V C | [quad_algebra.py](checks/quad_algebra.py), [quad_sign.py](checks/quad_sign.py) |
| Sharp comparison in class $\mathcal B$ | [sharp_outer_algebra.py](checks/sharp_outer_algebra.py), [sharp_outer.py](checks/sharp_outer.py), [sharp_inner_algebra.py](checks/sharp_inner_algebra.py), [sharp_inner.py](checks/sharp_inner.py) |
| Unrestricted lower and trial upper estimates | [near_f_algebra.py](checks/near_f_algebra.py), [near_f.py](checks/near_f.py), [trial.py](checks/trial.py) |
| Pressure restriction | [energy.py](checks/energy.py) |
| Variation on the competing limiting profiles | [selection.py](checks/selection.py) |
| Independent numerical examples | [regular.py](checks/regular.py) |

The arithmetic checks use exact integers, rational numbers and outward bounds. The diagnostic integrations only test selected examples. [Appendix A](paper/values.tex) explains the enclosures and the boundary of the computer-assisted arguments. The earlier electric comparison is in [Paper 3](https://doi.org/10.5281/zenodo.25685072). The [corresponding code](https://github.com/Evolvion/Sharp-Tidal-Bounds/tree/a077e526e81af1edb84e585374348ad63a127ca1) is pinned to the revision cited in Ref. 11.

## Replay Lean and rebuild the PDF and guide

The [Lean guide](lean/README.md) maps the paper to its proof statements and gives the replay commands. Begin with [the input equations](lean/KerrGaps/HartleHistory.lean), [the spin bounds](lean/KerrGaps/HartleBounds.lean), [the pressure restriction](lean/KerrGaps/HartleDominant.lean) and [the six strict bounds for class $\mathcal B$](lean/KerrGaps/HartleTable.lean). Lean checks the sign and interval estimates used in those comparisons independently of `verify.py`.

The [mass profile](lean/KerrGaps/HartleRigidity.lean) and [response limits](lean/KerrGaps/HartleMagnetic.lean) follow when $\bar Q\to q_{\rm B}$ in $\mathcal B$. The [infimum proofs](lean/KerrGaps/HartleInfima.lean) assume a regular uniform family approaching $C=4/9$ with the relevant perturbations. Constructing that family, the unrestricted trial sequence and the variation argument remain outside this formalization.

To rebuild the figure, manuscript and web edition, use the Python environment above and install Tectonic and Pandoc. The tested versions are Tectonic 0.17.0 and Pandoc 3.11.

```sh
.venv/bin/python -B build.py
```

This regenerates [Figure 1](paper/profiles.pdf) and the paper PDF and checks the references, metadata, links and bookmarks. It builds [the reader](guide/reader.py) from LaTeX, labels, bibliography and [explanations](guide/reader-notes.txt), [the explorer](guide/explorer.py) from the Lean source files and [the simulator data](guide/models.py) from the Figure 1 calculations. It checks local links, line numbers and the displayed Lean sources.

The first run may fetch TeX packages. With the same tool versions, fonts and a populated TeX cache, this command compares both PDFs and the four generated web files byte for byte without overwriting them.

```sh
.venv/bin/python -B build.py --offline --check
```
