import KerrGaps.RatioBridge

/-!
# Sharp ratio with the same surface and uniform star as the spin theorem

Only the projected flow, positive interior pressure, and the control
ceiling are used here. The terminal matching data are Sharp.Trace.
-/

noncomputable section
namespace KerrGaps.RatioBridge

open Sharp Matching
open Legendre (vA hA)
open Set

variable {p : Region.Path} {R : ℝ} {q : ℝ → ℝ} {u : Surface}

theorem basis_of_trace (tr : Trace p q vA hA R u) : Legendre.Basis u := by
  have ha := (Legendre.surface_geometry tr.adm tr.hc).low
  have hv := surface_V tr.adm tr.hc
  constructor
  · rw [← tr.Vext, Legendre.vA_eq ha, hv]
  · rw [← tr.Hext, Legendre.hA_eq ha, hv]

/-- Every trace from this flow has a representation by the coupled
comparison star. No incoming derivatives or central tidal slope
beyond those of Region.Flow occur among the assumptions. -/
theorem represented (f : Region.Flow p R) (c : Reference) (m : Ceiling p R)
    (vac : ∀ x < R, p.t x < V (p.A x)) (tr : Trace p q vA hA R u) :
    Legendre.Represented (c.B (5/3)) u := by
  have he : p.t R = V (p.A R) := by rw [tr.t, tr.A, surface_V tr.adm tr.hc]
  refine ⟨1, star f c m, regular f c m vac he, join f c m, tr.adm, tr.hc, basis_of_trace tr,
    ?_, ?_, ?_⟩
  · rw [A_eq f c m zero_lt_one]
    simpa [time] using tr.A
  · change close R (b p) 2 1 + 2*u.A = u.W
    rw [close_one, b, tr.W, tr.A]
    ring
  · change close R p.T 0 1 = u.T
    rw [close_one, tr.T]

theorem bound (f : Region.Flow p R) (c : Reference) (m : Ceiling p R)
    (vac : ∀ x < R, p.t x < V (p.A x)) (tr : Trace p q vA hA R u) :
    (72/(5*(308-81*Real.log 3)))/Ratio.joinI (c.B (5/3)) ^ 2 < u.Lambda/u.Ibar^2 := by
  rw [← Ratio.target_formula]
  exact (represented f c m vac tr).gap

theorem uniform_basis (c : Reference) : Legendre.Basis (referenceSurface c vA hA) := by
  have ha : (1:ℝ) < 5/3 := by norm_num
  have hv : V (5/3) = 4/3 := by nlinarith only [V_pos ha, V_square ha]
  have hr : (referenceSurface c vA hA).A = 5/3 := by norm_num [Surface.A, Surface.V, referenceSurface]
  have hs : (referenceSurface c vA hA).V = 4/3 := by norm_num [Surface.V, referenceSurface]
  constructor
  · rw [hr, hs, ← hv, ← Legendre.vA_eq ha]
    rfl
  · rw [hr, hs, ← hv, ← Legendre.hA_eq ha]
    rfl

theorem uniform_values (c : Reference) :
    (referenceSurface c vA hA).Lambda = 72/(5*(308-81*Real.log 3)) ∧
    (referenceSurface c vA hA).Ibar = Ratio.joinI (c.B (5/3)) := by
  let r := referenceSurface c vA hA
  have hc : r.c = (1-r.h^2)/2 := by norm_num [r, referenceSurface]
  have ha : r.A = 5/3 := by norm_num [r, referenceSurface, Surface.A, Surface.V]
  have hv : r.V = 4/3 := by norm_num [r, referenceSurface, Surface.V]
  have ht : r.T = 64/9 := by norm_num [r, referenceSurface, Surface.T, Surface.V]
  have hw : c.B (5/3)+2*r.A = r.W := by
    rw [ha]
    unfold Surface.W
    dsimp only [r, referenceSurface]
    ring
  have hb : Legendre.Basis r := uniform_basis c
  have hs : Admissible r := by
    obtain ⟨v, h⟩ := Legendre.basic (by norm_num : (0:ℝ) < (4/3)/(5/3)) (by norm_num)
    have hv' : 0 < r.Ve := by rw [hb.v, ha, hv]; exact v.1
    have hh' : 0 < r.He := by rw [hb.h, ha, hv]; exact h.1
    exact reference_admissible c hv' hh'
  constructor
  · change r.Lambda = _
    rw [Legendre.surface_Lambda hs hc hb, ha, hv, ht]
    exact Ratio.joinL_formula _ Ratio.join_primitive
  · change r.Ibar = _
    rw [inertia_slope hs hc hw, ha]
    rfl

/-- The two inequalities can use exactly the same referenceSurface.
The strict ceiling here implies the weak spin ceiling by Ceiling.weak. -/
theorem uniform (f : Region.Flow p R) (c : Reference) (m : Ceiling p R)
    (vac : ∀ x < R, p.t x < V (p.A x)) (tr : Trace p q vA hA R u) :
    (referenceSurface c vA hA).Lambda/(referenceSurface c vA hA).Ibar^2 <
      u.Lambda/u.Ibar^2 := by
  rw [(uniform_values c).1, (uniform_values c).2]
  exact bound f c m vac tr

/-- The mean-density ordering supplies the control ceiling in both results. -/
theorem uniform_of_mean (f : Region.Flow p R) (c : Reference) (m : Mean p R)
    (vac : ∀ x < R, p.t x < V (p.A x)) (tr : Trace p q vA hA R u) :
    (referenceSurface c vA hA).Lambda/(referenceSurface c vA hA).Ibar^2 <
      u.Lambda/u.Ibar^2 :=
  uniform f c (strict_cap f m) vac tr

end KerrGaps.RatioBridge
end
