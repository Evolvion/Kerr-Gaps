import KerrGaps.SharpGridTransfer
import KerrGaps.RatioBridgeBound
import KerrGaps.SpinSources
import KerrGaps.PressureProfile
import KerrGaps.SharpExteriorCenter

/-!
# Spin inequalities from the projected equations and surface data

All four comparisons invoke the finite signs proved in Lean. The sharp
result also requires a uniform reference solving the comparison equations
with bounded quadrupole. Its numerical estimates are conclusions.
-/

noncomputable section
namespace KerrGaps.SpinBounds

open Sharp Sharp.Exterior
open Legendre (vA hA)
open Set Filter Matching
open scoped Topology

namespace Motion

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} {u : Surface} (m : Motion p q r)

/-- Equivalent center input when the forced Hartle trace is available. -/
theorem of_trace {b₂ : ℝ → ℝ} (f : Region.Flow p r) (hc : ContinuousOn q (Iic r))
    (dq : Projected p q r) (hb : Tendsto b₂ atBot (𝓝 0))
    (he : ∀ᶠ x in atBot, q x = (p.A x-p.t x)^2*b₂ x +
      Projection.F (p.A x) (p.t x) (p.T x))
    (hp : ∀ x < r, p.t x < V (p.A x)) : Motion p q r :=
  ⟨f, hc, dq, projected_center f hb he, hp⟩

include m

/-- The gap is positive all the way to the surface. -/
theorem fixed {j : Source.Level} {δ : ℝ}
    (hs : ∀ x < r, 0 < fixedSource j p vA hA δ x) :
    0 < gap j p q vA hA (fun _ => δ) r :=
  m.integrate (cont_gap m.flow m.continuous j δ) (center_gap m.flow m.center m.pressure j δ)
    hs (fun x hx => fixed_derivative m.flow m.projected hx (m.pressure x hx).le
      (Legendre.laws (m.flow.low x hx.le)) j δ)

/-- Joint bound with no exterior estimates or residual signs as premises. -/
theorem joint (tr : Trace p q vA hA r u) :
    1 + u.Lambda/u.Ibar^2 + 9/2000 < u.Qbar := by
  have h := m.fixed (fun _ hx => m.joint_sign hx)
  rw [joint_match tr] at h
  exact joint_bound tr.adm (sub_pos.mp h)

theorem lifted (tr : Trace p q vA hA r u) : 1 + lift (B u.A) < u.Qbar := by
  have h := m.integrate (cont_lifted m.flow m.continuous)
    (center_lifted m.flow m.center m.pressure) (fun _ hx => m.unrestricted_sign hx)
    (fun x hx => lifted_derivative m.flow m.projected hx (m.pressure x hx).le
      (Legendre.laws (m.flow.low x hx.le)))
  rw [lifted_match tr] at h
  exact spin_bound tr.adm (sub_pos.mp h)

/-- The universal lower bound, including the dependence on the high-β
regime and an arbitrary number of crossings. -/
theorem unrestricted (tr : Trace p q vA hA r u) : 10063/10000 < u.Qbar := by
  have h := m.lifted tr
  unfold lift at h
  linarith only [h, show 0 ≤ (max (B u.A - 17/25) 0)^4 by positivity]

theorem pressure_cap (tr : Trace p q vA hA r u)
    (cap : ∀ y ≤ r, 104279*(p.A y)^2 ≤ 499^2) : 21/20 < u.Qbar := by
  have h := m.fixed (fun _ hx => m.pressure_sign cap hx)
  have he : gap .bare p q vA hA (fun _ => 1/20) r = u.Qp-u.bareLevel (1/20) := by
    simpa only [gap, physical, add_zero, outerGap] using tr.gap (1/20)
  rw [he] at h
  linarith only [spin_bound tr.adm (sub_pos.mp h)]

/-- Pass the pressure ceiling from physical radius to logarithmic time.
Only the represented value of A matters, so no inverse-map regularity
is needed here. -/
theorem dominant_energy (tr : Trace p q vA hA r u) {b : Pressure.Profile} {R : ℝ}
    (reg : b.Regular R)
    (link : ∀ y ≤ r, ∃ s ∈ Icc 0 R, p.A y = b.A s) : 21/20 < u.Qbar := by
  apply m.pressure_cap tr
  intro y hy
  obtain ⟨s,hs,he⟩ := link y hy
  rw [he]
  exact reg.ceiling hs

omit m in
theorem join_basis : 0 < vA (5/3) ∧ 0 < hA (5/3) := by
  have h : (1:ℝ) < 5/3 := by norm_num
  have he : V (5/3) = 4/3 := by
    nlinarith only [V_pos h, V_square h]
  rw [Legendre.vA_eq h, Legendre.hA_eq h, he]
  obtain ⟨hv,hh⟩ := Legendre.basic (by norm_num : (0:ℝ) < (4/3)/(5/3)) (by norm_num)
  exact ⟨hv.1, hh.1⟩

/-- Sharp comparison against the same uniform surface as the ratio theorem. -/
theorem uniform (tr : Trace p q vA hA r u) (c : Reference)
    (cap : ∀ y ≤ r, p.t y ≤ s p y/2)
    (finite : Tube.Bounded c) :
    (referenceSurface c vA hA).Qbar < u.Qbar := by
  obtain ⟨hl,hu⟩ := Tube.join_delta c finite
  have d : 0 ≤ delta c vA hA ∧ delta c vA hA ≤ 21243/1000000 := by
    constructor <;> linarith only [hl,hu]
  exact Sharp.uniform m.flow c cap m.continuous m.projected
    (Legendre.vA_continuous.mono Ioc_subset_Ioi_self)
    (Legendre.hA_continuous.mono Ioc_subset_Ioi_self)
    join_basis.1 join_basis.2 tr (Grid.checks c finite) (m.outer d)
    (center_outer m.flow m.center m.pressure _)
    ((eventually_lt_atBot r).mono m.pressure)

/-- The order on the mean density supplies both control ceilings. -/
theorem uniform_of_mean (tr : Trace p q vA hA r u) (c : Reference)
    (hm : RatioBridge.Mean p r) (finite : Tube.Bounded c) :
    (referenceSurface c vA hA).Lambda/(referenceSurface c vA hA).Ibar^2 < u.Lambda/u.Ibar^2 ∧
    (referenceSurface c vA hA).Qbar < u.Qbar := by
  have cap : RatioBridge.Ceiling p r := RatioBridge.strict_cap m.flow hm
  exact ⟨RatioBridge.uniform m.flow c cap m.pressure tr, m.uniform tr c cap.weak finite⟩

end Motion
end KerrGaps.SpinBounds
end
