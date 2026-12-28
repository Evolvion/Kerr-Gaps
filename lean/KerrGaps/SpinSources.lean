import KerrGaps.LegendreDerivative
import KerrGaps.SourceBounds
import KerrGaps.SharpExteriorLift

/-!
# Signs along a projected stellar trajectory

The pointwise bounds connect the actual differential equations for Qp
to the Legendre functions and integer certificates. No source signs,
corner tests, residual identities or exterior estimates are assumed.
-/

noncomputable section
namespace KerrGaps.SpinBounds

open Sharp Sharp.Exterior
open Legendre (vA hA)
open Set Filter
open scoped Topology

/-- Common hypotheses in logarithmic time. The projected rate is the
one for the physical Qp, before subtracting any trial level. -/
structure Motion (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Prop where
  flow : Region.Flow p r
  continuous : ContinuousOn q (Iic r)
  projected : Projected p q r
  center : Tendsto q atBot (𝓝 (2/3))
  pressure : ∀ x < r, p.t x < V (p.A x)

theorem core_sign {a : Quadrupole.Box} (ha : Quadrupole.Endpoints a) :
    0 < a.p₀ + a.θ*a.p₁ :=
  Quadrupole.affine_positive ha.scale ha.lo ha.hi ha.left ha.right

namespace Motion

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} (m : Motion p q r)
include m

theorem geometry {x : ℝ} (hx : x < r) : Region.Geometry (p.A x) (p.t x) (V (p.A x)) :=
  (restrict m.flow hx.le).geometry (V_pos (m.flow.low x hx.le))
    (V_square (m.flow.low x hx.le)) (m.pressure x hx).le

theorem box {x : ℝ} (hx : x < r) :
    Region.Box (B (p.A x)) (ρ p x) (χ p x) (θ p x) :=
  (restrict m.flow hx.le).box (V_pos (m.flow.low x hx.le))
    (V_square (m.flow.low x hx.le)) (m.pressure x hx).le

theorem joint_sign {x : ℝ} (hx : x < r) :
    0 < fixedSource .joint p vA hA (9/2000) x := by
  obtain ⟨hl, hh⟩ := Legendre.joint_chart (m.geometry hx)
  have he := Source.joint_endpoints (m.box hx) one_pos hl hh
  exact (fixed_sign m.flow hx (m.pressure x hx).le .joint vA hA (9/2000)
    (core_sign he)).2 (m.pressure x hx)

theorem pressure_sign (cap : ∀ y ≤ r, 104279*(p.A y)^2 ≤ 499^2) {x : ℝ} (hx : x < r) :
    0 < fixedSource .bare p vA hA (1/20) x := by
  have g := m.geometry hx
  obtain ⟨hl, hh⟩ := Legendre.energy_chart g (cap x hx.le)
  obtain ⟨hb, _, ht⟩ := (restrict m.flow hx.le).energy_box g.pos g.vac g.cap
    (fun y hy => cap y (hy.trans hx.le))
  have he := Source.energy_endpoints (m.box hx) hb ht.le one_pos hl hh
  exact (fixed_sign m.flow hx g.cap .bare vA hA (1/20) (core_sign he)).2 (m.pressure x hx)

theorem unrestricted_sign {x : ℝ} (hx : x < r) : 0 < liftedSource p vA hA x := by
  have g := m.geometry hx
  obtain ⟨hl,hh⟩ := Legendre.unrestricted_chart g
  dsimp only [liftedSource]
  split
  next h =>
    have he := Source.low_endpoints (m.box hx) h one_pos hl hh
    exact (fixed_sign m.flow hx g.cap .bare vA hA (63/10000) (core_sign he)).2 (m.pressure x hx)
  next h =>
    have hr : ρ p x < 1 := (div_lt_one g.pos).mpr (m.pressure x hx)
    have he := Source.high_endpoints (m.box hx) (le_of_not_ge h) hr one_pos hl hh
    have hv := V_pos g.low
    have ha := m.flow.posA x hx.le
    have hp := H_pos g.low
    exact mul_pos (by positivity) (core_sign he)

/-- In particular, the endpoint A = 5/3 is part of the outer test. -/
theorem outer_beta {x : ℝ} (hx : x < r) (ha : p.A x ≤ 5/3) : B (p.A x) ≤ 1/2 := by
  have g := m.geometry hx
  have he : B (p.A x)^2 * (p.A x+1) = p.A x-1 := g.beta_square
  by_contra! h
  have hn : (0:ℝ) < (B (p.A x)^2-(1/2)^2)*(p.A x+1) :=
    mul_pos (by nlinarith only [h]) (by linarith only [g.low])
  linarith only [hn,he,ha]

theorem outer {δ : ℝ} (d : 0 ≤ δ ∧ δ ≤ 21243/1000000) :
    OuterSource p q vA hA δ r := by
  refine outer_source m.flow m.projected δ (fun y hy _ => (m.pressure y hy).le)
    (fun y hy _ => Legendre.laws (m.flow.low y hy.le)) ?_
  intro y hy ha
  obtain ⟨hl, hh⟩ := Legendre.joint_chart (m.geometry hy)
  exact core_sign (Source.outer_endpoints (m.box hy) (m.outer_beta hy ha) one_pos d hl hh)

/-- The single comparison over the full half-line, independent of how
many times the radial trajectory crosses the quartic cut. -/
theorem integrate {e s : ℝ → ℝ} (hc : ContinuousOn e (Iic r))
    (hz : Tendsto e atBot (𝓝 0)) (hs : ∀ x < r, 0 < s x)
    (hd : ∀ x < r, HasDerivWithinAt e (damping p x*e x+s x) (Ici x) x) :
    0 < e r := by
  refine Comparison.from_center hc (cont_damping m.flow) hd hz ?_
    (fun x hx => (hs x hx).le)
  filter_upwards [eventually_lt_atBot r] with x hx
  have f := restrict m.flow hx.le
  exact ⟨div_nonpos_of_nonpos_of_nonneg (f.damping_neg.1.trans f.damping_neg.2.le)
    (f.posA x le_rfl).le, hs x hx⟩

end Motion
end KerrGaps.SpinBounds
end
