# Lean guide for Paper 4

[Paper](../Kerr-Gaps.pdf) · [Library imports](KerrGaps.lean) · [Axiom audit](Audit.lean) · [Python checks and PDF build](../README.md)

**Start with [the input data](KerrGaps/HartleHistory.lean) and [the six inequalities](KerrGaps/HartleTable.lean).** The comparison takes a regular stellar solution as input. Each response is read at the same surface. Under nonincreasing mean density, the proof compares all six entries in Table I to one explicitly constructed limiting sphere. The sequence results below distinguish a lower bound, a sharp infimum and the consequences of approaching that infimum.

## Results to inspect

Names are relative to `KerrGaps.Hartle`. Each link opens the file with the final statement. The `Regular` and `Ordered` hypotheses appear before the theorem when introduced as section variables.

| Paper claim | Entry point | What Lean derives |
|---|---|---|
| Theorem 1, all regular fluids | [`Star.Regular.fluid`](KerrGaps/HartleBounds.lean) | $\bar I>4$, $\bar Q>1.0063$ and $\bar Q>1+\Lambda_2/\bar I^2+9/2000$. |
| Theorem 1, $p\le\varepsilon$ | [`Star.Regular.dominant_energy`](KerrGaps/HartleDominant.lean) | $\bar Q>1.05$ without a density ordering. The pressure ceiling is proved on the same background. |
| Class $\mathcal B$ | [`Star.Regular.mean_order`](KerrGaps/HartleDensity.lean) | The local condition $E\le3z$ is equivalent to nonincreasing mean density along the radial clock. |
| Table I, column $\mathcal B$ | [`Star.Regular.table`](KerrGaps/HartleTable.lean) | Strict bounds on $\bar Q-1$, $\bar I-4$, $\Lambda_2$, $\Lambda_2/\bar I^2$, $S_{2,+}$ and $-S_{2,-}$. [`ordered`](KerrGaps/HartleBounds.lean), [`inertia`](KerrGaps/UniformInertia.lean) and [`electric`](KerrGaps/HartleTable.lean) require no magnetic modes. |
| Sharpness in $\mathcal B$ | [`Saturation.Sequence.infima` and `magnetic_infima`](KerrGaps/HartleInfima.lean) | The six reference values are greatest lower bounds given a regular uniform family with $C\to4/9$ and the relevant perturbations. |
| Theorem 3, spin approaching $q_{\rm B}$ in $\mathcal B$ | [`rigidity`](KerrGaps/HartleRigidity.lean) · [`i_love`](KerrGaps/HartlePair.lean) · [`responses`](KerrGaps/HartleMagnetic.lean) | Uniform convergence of the mass profile in units of $M$, convergence of $\bar I$ and $\Lambda_2$, and the two magnetic limits when the corresponding modes are supplied. The sequence may contain nonuniform stars. |

## Physical inputs

- [`Star.Regular`](KerrGaps/HartleHistory.lean) specifies a monotone map from the normalized clock $\tau$ to log radius, the right derivatives in the [stellar and dipole](KerrGaps/Reduction.lean) and [Hartle](KerrGaps/Projection.lean) equations, and continuity of the matched fields. It assumes $0<2m/r<1$, nonnegative density, positive pressure inside, zero surface pressure and positivity of the indicated metric and mode factors. Density may jump.
- The five central limits are $z,P,\eta,B_2\to0$ and $t_2\to1/2$. The [projection](KerrGaps/Projection.lean) eliminates the freedom to add a homogeneous perturbation. [`surface_eq`](KerrGaps/HartleBounds.lean) recovers the adopted [vacuum matching formulas](KerrGaps/Matching.lean) from the projected variables.
- [`Mode.Regular`](KerrGaps/HartleMagnetic.lean) adds a positive axial mode and its log-radius derivative, with the appropriate linear equations, continuity and central log slope 3. Both signs use the same mass and pressure fields.
- [`Saturation.Sequence`](KerrGaps/UniformLimits.lean) assumes eventual regular uniform density and convergence of compactness. No response limit, coefficient sign, or enclosure of a limiting observable is a hypothesis of the infimum proofs.

## Two directions of the limit argument

**Approaching the bound.** For a regular uniform sphere, [`UniformClock`](KerrGaps/UniformClock.lean) compares the solution with the limiting one at the same local compactness $m/r$. Here $h=\sqrt{1-2m/r}$ is the radial metric factor. Inside the star it need not equal the lapse. Set $j=1+2h$ and $w=j-A$. The identity $A\,dw/d\tau=w(w-2)$ permits a [common error estimate](KerrGaps/UniformTracking.lean) proportional to $(w/2)^{1/20}$ all the way from the center. At the surface $w\to0$ as $C\to4/9$. The [spin estimate](KerrGaps/UniformSpinError.lean) and [surface limit](KerrGaps/UniformReadout.lean) then give $\bar Q\to q_{\rm B}$. This proves convergence conditional on the existence of the stated regular family.

**What a small spin excess forces.** In any ordered sequence with $\bar Q\to q_{\rm B}$, [the last crossing of $A=5/3$](KerrGaps/RigidityCrossing.lean) is a conclusion. [Interior convergence](KerrGaps/RigiditySelection.lean) fixes the data there. Beyond it [the inertia rate](KerrGaps/RigidityBridgeInertia.lean) satisfies $|d\bar I/d\tau|V^6\le288(V-t)$ for the local vacuum readout. The [tail estimate](KerrGaps/RigidityTail.lean) first controls reciprocal inertia, then bounds the change in each response. For $x=r/M\ge0$, the limiting [mass fraction](KerrGaps/RigidityProfile.lean) is $\min\{(4x/9)^3,1\}$. This allows a light atmosphere extending beyond $x=9/4$.

## How to check the arithmetic

| Obligation | Where it is discharged |
|---|---|
| Spin source signs | [Integer polynomial expansion](KerrGaps/Orthant.lean), [64 corner tests](KerrGaps/SourceChecks.lean) and [real-domain bounds](KerrGaps/SourceBounds.lean) supply the signs in [the stellar rates](KerrGaps/SpinSources.lean). The four exterior corners in each of 16 tests leave the other variables continuous. |
| Pressure comparison | [Degree-80 witness](KerrGaps/PressureWitness.lean) and [exact residual bounds](KerrGaps/PressureExact.lean) on the full pressure interval feed [the barrier proof](KerrGaps/HartleBarrier.lean). |
| Limiting solution | [Convergent real series](KerrGaps/UniformSeries.lean) construct the [bounded reference](KerrGaps/UniformReference.lean) and [axial modes](KerrGaps/UniformAxial.lean). The [exterior basis](KerrGaps/LegendreDerivative.lean) and [ratio comparison](KerrGaps/RatioBridgeBound.lean) use the same surface. |
| Sharp spin comparison | [Outward arithmetic](KerrGaps/Band.lean) uses integer units of $10^{-30}$. [Polynomial enclosures](KerrGaps/BandPolynomial.lean), [the residual estimate](KerrGaps/SharpEstimates.lean) and [35 sign bounds](KerrGaps/SharpGridTransfer.lean) certify the inner branch. [The join](KerrGaps/SharpJoin.lean) and [spin comparison](KerrGaps/SpinBounds.lean) allow repeated crossings. |
| Six reference values | [Spin, inertia, tide and ratio](KerrGaps/UniformDigits.lean) and [both magnetic signs](KerrGaps/MagneticDigits.lean) give open intervals with exact rational endpoints. The Lean proof uses degree-48 witnesses independently of the Python calculation in Appendix A. |

In particular, Lean encloses the same $q_{\rm B}$ that appears in the comparisons between $1.021242052548009419$ and $1.021242052548009420$. The finite checks use kernel reduction on exact data. Replaying the Lean library requires no Python numerical result.

## Other comparison lemmas

- [Axial contact](KerrGaps/Axial.lean), [sign propagation](KerrGaps/Comparison.lean) and [the general signed response](KerrGaps/Bounds.lean) apply to the reduced equations with comparison curves and basis signs as inputs. [The upper inertia bound](KerrGaps/Upper.lean) takes a reference curve with its differential equation and endpoint.
- [Coupling](KerrGaps/Coupling.lean) bounds the electric deficit in terms of the dipole. [Core](KerrGaps/Core.lean) derives $T=(A+1)^2$ from the bounded nonnegative flux on the incoming uniform branch.
- The [abstract spin comparison](KerrGaps/Quadrupole.lean) makes its source tests hypotheses. [SpinBounds](KerrGaps/SpinBounds.lean), [UniformBounds](KerrGaps/UniformBounds.lean) and [StellarBounds](KerrGaps/StellarBounds.lean) discharge those hypotheses before the results are applied to a regular star.

## Scope of verification

The physical equations, interface prescription and observable normalization are inputs. Existence of regular stellar solutions and of the uniform approximating family requires separate analysis. The formalized results cover the ordered quadrupole limits and selected broader comparisons. Work outside the complete replay includes the general result for all multipoles, the unrestricted trial sequence, the variation argument and the class $\mathcal F$ infima and rigidity claims. [Higher tidal orders](KerrGaps/RigidityHigher.lean) are treated only under additional atmospheric estimates. The diagnostic integrations are separate.

## Reproduce the build

Use Git, Elan, Python 3.11 or later and the versions pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). These commands assume that the current directory is `lean`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 -B replay.py
```

Lake obtains the pinned dependencies on first use. The toolchain is Lean 4.35.0-rc3. The tested mathlib revision is `c55e6e786f49471c72fbddbec5415808896aec1e`. No proof file from another paper is imported.

The tested offline route uses a directory containing already built Lake packages. Run the following from the same directory, replacing the example path with the actual location of the packages.

```sh
python3 -B replay.py --packages /path/to/.lake/packages
```

[replay.py](replay.py) checks the Lean version and the Git revision of each dependency. It uses those trusted dependencies to compile every local proof from source in an empty temporary directory with warnings treated as errors. It then runs the axiom audit and `leanchecker -v KerrGaps`. Use `--jobs 1` to limit parallel compilation. Revision checks alone do not authenticate the installed compiler, dependency sources or binary caches.

The library has **148 modules and 1,502 named theorems and lemmas**. This count includes private lemmas and excludes compiler-generated declarations. Use the claim table above to assess coverage. The audit checks all local theorem declarations, including generated ones, and allows only `propext`, `Classical.choice` and `Quot.sound`. A successful run ends with `Kernel replay completed for the local library.`
