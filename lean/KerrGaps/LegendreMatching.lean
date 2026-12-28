import KerrGaps.LegendreBounds
import KerrGaps.RatioSharp

/-!
# Matching the exterior basis to the sharp ratio theorem

The real Legendre derivatives and the electric primitive give the
same decaying vacuum solution. Their normalization here is that of
Matching.Surface, so the final statement concerns the observables.
-/

noncomputable section
namespace KerrGaps.Legendre

open KerrGaps.Ratio (Geometry primitive tide)
open Set

section Vacuum

variable {A V H c : ℝ} (g : Geometry A V H c)
include g

theorem inverse_coordinate : 1/(V/A) = A/V := by
  have ha := g.posA
  have hv := g.pos
  field_simp

theorem square_coordinate : (A/V)^2-1 = 1/V^2 := by
  have hv := g.pos
  field_simp
  linarith only [g.vac]

theorem compactness : (V/A)/(1+V/A) = c := by
  have ha := g.posA
  have hv := g.pos
  have he : H*(A+V) = 1 := by rw [g.red]; linarith only [g.vac]
  rw [g.comp]
  field_simp
  linarith only [he]

theorem redshift : (1-V/A)/(1+V/A) = H^2 := by
  have ha := g.posA
  have hv := g.pos
  have hc := compactness g
  rw [show H^2 = 1-2*c by linarith only [g.idC], ← hc]
  field_simp
  ring

theorem log_coordinate : logRatio (A/V) = 2*Real.log (V+A) := by
  have ha := g.posA
  have hv := g.pos
  have hm : 0 < A-V := g.red ▸ g.posH
  have he : (A/V+1)/(A/V-1) = (V+A)^2 := by
    rw [show A/V-1 = (A-V)/V by field_simp]
    field_simp
    linear_combination (V+A) * g.vac
  unfold logRatio
  rw [he, Real.log_pow]
  norm_num

theorem second_primitive : Q₂ (A/V) = 8*primitive V := by
  have hv := g.pos
  unfold Q₂ primitive
  rw [g.root_eq, log_coordinate g, square_coordinate g]
  field_simp
  ring

theorem first_primitive : V*Q₁ (A/V) = 8*A*primitive V-2*V^5 := by
  have hv := g.pos
  unfold Q₁ primitive
  rw [g.root_eq, log_coordinate g, square_coordinate g]
  field_simp
  linear_combination (4*V^3-3*V) * g.vac

theorem Ve_scaled : c^5*Ve (V/A) = 4*H^3*(V^5-4*A*primitive V) := by
  have hc := g.posC
  unfold Ve
  rw [inverse_coordinate g, compactness g, redshift g]
  field_simp
  rw [g.comp]
  linear_combination -(2*H^3) * first_primitive g

theorem He_scaled : c^5*He (V/A) = 8*H^4*primitive V := by
  have hc := g.posC
  have hv := g.pos
  unfold He
  rw [inverse_coordinate g, compactness g, redshift g, square_coordinate g, second_primitive g]
  field_simp
  rw [g.comp]
  ring

end Vacuum

section Surface

variable {s : Matching.Surface}

/-- The basis at the same Schwarzschild coordinate as the stellar surface. -/
structure Basis (s : Matching.Surface) : Prop where
  v : s.Ve = Ve (s.V/s.A)
  h : s.He = He (s.V/s.A)

theorem surface_geometry (a : Matching.Admissible s) (hc : s.c = (1-s.h^2)/2) :
    Geometry s.A s.V s.h s.c := by
  have hh := a.h
  have hp := a.c
  have hv : 0 < s.V := div_pos hp hh
  have he : s.c = s.h*s.V := by unfold Matching.Surface.V; field_simp
  have hr : s.h = s.A-s.V := by unfold Matching.Surface.A; ring
  have hg : s.V^2 = s.A^2-1 := by unfold Matching.Surface.A; linarith only [he, hc]
  exact ⟨by nlinarith only [hr, hh, hv, hg], hv, hg, hr, he⟩

theorem surface_Z (g : Geometry s.A s.V s.h s.c) :
    s.Z = s.c*s.h/2*(4*s.A-s.T/s.V^2) := by
  have hv := g.pos
  unfold Matching.Surface.Z Matching.Surface.T
  field_simp
  linear_combination -(4*s.c) * g.idAH

theorem surface_Me (g : Geometry s.A s.V s.h s.c) (b : Basis s) :
    s.c^5*s.Me = 4*s.h*(s.V^5-primitive s.V*(4*s.A-s.T/s.V^2)) := by
  have hh := g.posH
  have hv := g.pos
  unfold Matching.Surface.Me Matching.Surface.T
  rw [b.v, b.h]
  field_simp
  linear_combination Ve_scaled g + s.t₂ * He_scaled g

theorem surface_Lambda (a : Matching.Admissible s) (hc : s.c = (1-s.h^2)/2)
    (b : Basis s) :
    s.Lambda = tide s.A s.V (primitive s.V) s.T := by
  have g := surface_geometry a hc
  have hm := surface_Me g b
  have hp := a.c
  have hh := a.h
  have he := Matching.exterior_pos a
  have hd : 0 < s.V^5-primitive s.V*(4*s.A-s.T/s.V^2) :=
    pos_of_mul_pos_right (hm ▸ (show 0 < s.c^5*s.Me by positivity)) (by positivity)
  unfold Matching.Surface.Lambda tide
  rw [surface_Z g]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination -(15*s.c*(4*s.A-s.T/s.V^2)) * hm

/-- The measured tide at a given moment of inertia. The input B is the
uniform-reference dipole at the join and the hypothesis j identifies it
at all crossings. The limiting uniform star itself is outside Regular. -/
theorem observable_bound {R B : ℝ} {p : Coupling.Star R}
    (r : Ratio.Profile.Regular p) (j : Ratio.Profile.Join p B)
    (a : Matching.Admissible s) (hc : s.c = (1-s.h^2)/2) (basis : Basis s)
    (ha : Ratio.Profile.A p R = s.A) (hb : p.b R+2*s.A = s.W) (ht : p.T R = s.T) :
    (72/(5*(308-81*Real.log 3)))/Ratio.joinI B ^ 2 < s.Lambda/s.Ibar^2 := by
  have hs : R ∈ Ioc 0 R := right_mem_Ioc.mpr r.radius
  have g := Ratio.Profile.geometry p hs
  have f := surface_geometry a hc
  have hv : Ratio.Profile.V p R = s.V := by
    have hg := g.vac
    rw [ha] at hg
    nlinarith only [hg, f.vac, g.pos, f.pos]
  have hh : Ratio.Profile.H p R = s.h := by rw [g.red, ha, hv, ← f.red]
  have h := r.surface_bound j
  unfold Ratio.Profile.L Ratio.Profile.U at h
  rw [Ratio.Profile.inertia_eq p hs, ha, hv, hh, ht] at h
  rw [surface_Lambda a hc basis, Matching.inertia_slope a hc hb]
  exact h

end Surface

section Sharpness

open Filter
open scoped Topology

/-- A common class of surface data with the same uniform reference B. -/
def Represented (B : ℝ) (s : Matching.Surface) : Prop :=
  ∃ (R : ℝ) (p : Coupling.Star R), Ratio.Profile.Regular p ∧ Ratio.Profile.Join p B ∧
    Matching.Admissible s ∧ s.c = (1-s.h^2)/2 ∧ Basis s ∧ Ratio.Profile.A p R = s.A ∧
    p.b R+2*s.A = s.W ∧ p.T R = s.T

theorem Represented.gap {B : ℝ} {s : Matching.Surface} (h : Represented B s) :
    Ratio.target B < s.Lambda / s.Ibar^2 := by
  obtain ⟨_, _, r, j, a, hc, b, ha, hb, ht⟩ := h
  rw [Ratio.target_formula]
  exact observable_bound r j a hc b ha hb ht

/-- Simultaneous convergence on the same sequence suffices for sharpness.
The construction of the limiting sequence is a separate input. -/
theorem sharpness {B : ℝ} {S : Set Matching.Surface}
    (hs : ∀ s ∈ S, Represented B s)
    (u : ℕ → Matching.Surface) (hu : ∀ n, u n ∈ S)
    (hi : Tendsto (fun n => (u n).Ibar) atTop (𝓝 (Ratio.joinI B)))
    (hl : Tendsto (fun n => (u n).Lambda) atTop (𝓝 (72/(5*(308-81*Real.log 3))))) :
    IsGLB ((fun s : Matching.Surface => s.Lambda/s.Ibar^2) '' S) (Ratio.target B) ∧
      ∀ s ∈ S, Ratio.target B < s.Lambda/s.Ibar^2 := by
  obtain ⟨_, p, _, j, _⟩ := hs _ (hu 0)
  have hpos : 0 < Ratio.joinI B := by
    linarith only [Ratio.joinI_gt_four p.root_pos p.root j.lower]
  have hlim : Tendsto (fun n => (u n).Lambda/(u n).Ibar^2) atTop (𝓝 (Ratio.target B)) := by
    rw [Ratio.target_formula]
    exact hl.div (hi.pow 2) (pow_ne_zero _ hpos.ne')
  refine ⟨⟨?_, ?_⟩, fun s h => (hs s h).gap⟩
  · rintro _ ⟨s, h, rfl⟩
    exact (hs s h).gap.le
  · intro l he
    by_contra! h
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h).exists
    exact hn.not_ge (he ⟨u n, hu n, rfl⟩)

end Sharpness
end KerrGaps.Legendre
end
