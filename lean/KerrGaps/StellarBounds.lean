import KerrGaps.UniformBounds
import KerrGaps.InertiaKerr

/-!
# Reading all three observables directly from one projected trajectory

The only surface condition is t = √(A²−1). Here we use the Schwarzschild
matching formulas as the definitions of the dimensionless observables.
Admissibility, including the exterior signs, is proved from the flow.
-/

noncomputable section
namespace KerrGaps.Stellar

open Set Matching Sharp Legendre
open Rigidity.Bridge (inertia_gt_four vacuum_geometry)

/-- Vacuum matching of the projected solution at the final sphere. -/
def surface (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Surface :=
  let v := V (p.A r)
  let h := H (p.A r)
  ⟨h*v, h, p.W r/h - 4, p.T r/(2*h*v^2),
    (q r - Projection.F (p.A r) v (p.T r))/h^2, vA (p.A r), hA (p.A r)⟩

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ}

theorem basis_pos {a : ℝ} (hl : 1 < a) (hu : a < 3) : 0 < vA a ∧ 0 < hA a := by
  have ha := zero_lt_one.trans hl
  have hv := V_pos hl
  have h : V a/a ≤ 33/35 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [V_square hl, show 0 < V a by exact hv, ha,
      pow_le_pow_left₀ ha.le hu.le 2]
  obtain ⟨⟨he,_⟩,hj,_⟩ := basic (div_pos hv ha) h
  rw [vA_eq hl,hA_eq hl]
  exact ⟨he,hj⟩

theorem trace (f : Region.Flow p r) (q : ℝ → ℝ)
    (endpt : p.t r = V (p.A r)) : Trace p q vA hA r (surface p q r) := by
  have hl := f.low r le_rfl
  have g := vacuum_geometry hl
  have hh := g.posH
  have hv := g.pos
  have ht := f.T_pos r le_rfl
  have hw : 4*H (p.A r) < p.W r := by rw [H,← endpt]; exact f.dragging
  let u := surface p q r
  have he : u.V = V (p.A r) := mul_div_cancel_left₀ _ hh.ne'
  have ha : u.A = p.A r := by
    rw [Surface.A,he]
    change H (p.A r) + _ = _
    rw [H,sub_add_cancel]
  have hT : u.T = p.T r := by
    rw [Surface.T,he]
    exact mul_div_cancel₀ _ (show 2*H (p.A r)*V (p.A r)^2 ≠ 0 by positivity)
  have hc : u.c = (1-u.h^2)/2 := g.idC
  have had : Admissible u := by
    obtain ⟨v,h⟩ := basis_pos hl (f.high r le_rfl)
    exact ⟨g.posC,hh,sub_pos.mpr ((lt_div_iff₀ hh).mpr hw),
      (div_pos ht (by positivity : 0 < 2*H (p.A r)*V (p.A r)^2)).le,v,h⟩
  change Trace p q vA hA r u
  refine ⟨had,hc,ha.symm,endpt.trans he.symm,?_,hT.symm,?_,?_,?_⟩
  · change p.W r = H (p.A r)*(4+(p.W r/H (p.A r)-4))
    rw [add_sub_cancel, mul_div_cancel₀ _ hh.ne']
  · rw [Surface.Qp,Surface.F,ha,hT,he]
    change q r = H (p.A r)^2*((q r-Projection.F (p.A r) (V (p.A r)) (p.T r))/
      H (p.A r)^2)+Projection.F (p.A r) (V (p.A r)) (p.T r)
    rw [mul_div_cancel₀ _ (pow_pos hh 2).ne',sub_add_cancel]
  · rw [ha]; rfl
  · rw [ha]; rfl

theorem matched_inertia (f : Region.Flow p r) (q : ℝ → ℝ)
    (endpt : p.t r = V (p.A r)) : (surface p q r).Ibar = Rigidity.Bridge.inertia p r := by
  have tr := trace f q endpt
  unfold Rigidity.Bridge.inertia
  change _ = dipoleInertia (p.A r) _ (surface p q r).h
  rw [tr.A]
  apply inertia_slope tr.adm tr.hc
  rw [b,← tr.A,sub_add_cancel,tr.W]

variable (m : SpinBounds.Motion p q r) (endpt : p.t r = V (p.A r))
include m endpt

/-- No ordering of the density is needed. -/
theorem fluid :
    let u := surface p q r
    4 < u.Ibar ∧ 10063/10000 < u.Qbar ∧
      1 + u.Lambda/u.Ibar^2 + 9/2000 < u.Qbar := by
  have tr := trace m.flow q endpt
  refine ⟨?_,m.unrestricted tr,m.joint tr⟩
  rw [matched_inertia m.flow q endpt]
  exact inertia_gt_four m.flow (fun y hy => (m.pressure y hy).le)

/-- Both strict bounds compare to the very same explicit reference. -/
theorem mean_density (mean : RatioBridge.Mean p r) :
    let u := surface p q r
    let a := Uniform.endpoint
    a.Lambda/a.Ibar^2 < u.Lambda/u.Ibar^2 ∧ a.Qbar < u.Qbar :=
  Uniform.comparison m (trace m.flow q endpt) mean

theorem dominant_energy {b : Pressure.Profile} {R : ℝ} (reg : b.Regular R)
    (link : ∀ y ≤ r, ∃ s ∈ Icc 0 R, p.A y = b.A s) :
    21/20 < (surface p q r).Qbar :=
  m.dominant_energy (trace m.flow q endpt) reg link

end KerrGaps.Stellar
