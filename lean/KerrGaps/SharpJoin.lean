import KerrGaps.SharpControls
import KerrGaps.SharpFlow
import KerrGaps.Matching
import KerrGaps.Projection
import Mathlib.Analysis.Real.Sqrt

/-!
# Matching the exterior and interior levels at A=5/3

The four scalar coefficients in the exterior level determine all five
coefficients of the interior comparison. Equality at the reference star
will imply equality for arbitrary values of W and T at the same A.
-/

noncomputable section
namespace KerrGaps.Sharp

open Set Matching

def V (A : ℝ) : ℝ := Real.sqrt (A^2-1)
def H (A : ℝ) : ℝ := A-V A

/-- The exterior level without the additive tide term. -/
def bare (A W T Ve He δ : ℝ) : ℝ :=
  let v := V A
  let h := H A
  let c := h*v
  let y := T/(2*h*v^2)
  Projection.F A v T + (W-4*h)^2/36*(y*(1+c)-1+5*δ*((Ve+y*He)/h^2)/8)

def outerGap (p : Region.Path) (q Ve He : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  q x - bare (p.A x) (p.W x) (p.T x) (Ve (p.A x)) (He (p.A x)) δ

/-- The coefficients in F₀+F₁ T+(g₀+g T)(W-4H)². -/
def F₀ (A : ℝ) : ℝ := 2*A*H A/3
def F₁ (A : ℝ) : ℝ := H A/3 + 1/(6*V A)
def g₀ (A Ve δ : ℝ) : ℝ := (-1+5*δ*Ve/(8*(H A)^2))/36
def g₁ (A He δ : ℝ) : ℝ :=
  (1+H A*V A+5*δ*He/(8*(H A)^2))/(72*H A*(V A)^2)

theorem bare_form (A W T Ve He δ : ℝ) :
    bare A W T Ve He δ =
      Spin.exteriorLevel (F₀ A) (F₁ A) (g₀ A Ve δ) (g₁ A He δ) (W-4*H A) T := by
  unfold bare Projection.F Spin.exteriorLevel F₀ F₁ g₀ g₁ H
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem surface_V {x : Surface} (p : Admissible x) (hc : x.c = (1-x.h^2)/2) :
    V x.A = x.V := by
  have hh : x.h*x.V = x.c := mul_div_cancel₀ _ p.h.ne'
  have he : x.A^2-1 = x.V^2 := by
    unfold Surface.A
    linarith only [hh, hc]
  rw [V, he, Real.sqrt_sq (show 0 ≤ x.V from (div_pos p.c p.h).le)]

theorem surface_bare {x : Surface} (p : Admissible x) (hc : x.c = (1-x.h^2)/2)
    (δ : ℝ) : bare x.A x.W x.T x.Ve x.He δ = x.bareLevel δ := by
  have hv := surface_V p hc
  have hh : H x.A = x.h := by rw [H, hv, Surface.A, add_sub_cancel_right]
  have hcv : x.h*x.V = x.c := mul_div_cancel₀ _ p.h.ne'
  have ht : x.T/(2*x.h*x.V^2) = x.t₂ := by
    unfold Surface.T
    exact mul_div_cancel_left₀ _ (mul_pos (mul_pos (by norm_num) p.h)
      (pow_pos (div_pos p.c p.h) 2)).ne'
  simp only [bare, hv, hh, hcv, ht]
  rfl

/-- The five initial coefficients at the transition. -/
structure JoinData where
  L : ℝ
  m : ℝ
  k : ℝ
  p : ℝ
  g : ℝ

def joinData (c : Reference) (Ve He : ℝ → ℝ) (δ : ℝ) : JoinData :=
  let A := (5/3 : ℝ)
  let N := (A+1)^2
  let u := c.B A+2*A-4*H A
  let g := g₁ A (He A) δ
  let m := g₀ A (Ve A) δ + g*N
  ⟨2*m*u, m, F₁ A + g*u^2, 2*g*u, g⟩

def Reference.slice (c : Reference) (j : JoinData) (A : ℝ) : Slice where
  A := A
  B := c.B A
  B' := c.B' A
  Q := c.Q A
  Q' := c.Q' A
  L := j.L + (15/8)*(A-5/3)
  m := j.m
  k := j.k + (3/20)*(A-5/3)
  p := j.p
  g := j.g

def innerGap (c : Reference) (j : JoinData) (p : Region.Path) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q x - (c.slice j (p.A x)).P (Z c p x) (p.T x)

/-- A single scalar equality at the uniform surface. -/
def Matches (c : Reference) (Ve He : ℝ → ℝ) (δ : ℝ) : Prop :=
  let A := (5/3 : ℝ)
  c.Q A = bare A (c.B A+2*A) ((A+1)^2) (Ve A) (He A) δ

theorem join_level {c : Reference} {Ve He : ℝ → ℝ} {δ : ℝ} (hm : Matches c Ve He δ)
    (W T : ℝ) :
    (c.slice (joinData c Ve He δ) (5/3)).P (W-2*(5/3)-c.B (5/3)) T =
      bare (5/3) W T (Ve (5/3)) (He (5/3)) δ := by
  dsimp only [Matches] at hm
  rw [bare_form] at hm ⊢
  let z := W-2*(5/3)-c.B (5/3)
  let N := ((5/3:ℝ)+1)^2
  have h := Spin.join_identity hm z (N-T)
  have he : c.B (5/3)+2*(5/3)-4*H (5/3)+z = W-4*H (5/3) := by unfold z; ring
  unfold N at h
  rw [he, sub_sub_cancel] at h
  simpa only [Slice.P, Slice.N, Slice.s, Reference.slice, joinData,
    sub_self, mul_zero, add_zero, z] using h

theorem join_gap {c : Reference} {Ve He : ℝ → ℝ} {δ : ℝ} (hm : Matches c Ve He δ)
    {p : Region.Path} (q : ℝ → ℝ) {x : ℝ} (ha : p.A x = 5/3) :
    outerGap p q Ve He δ x = innerGap c (joinData c Ve He δ) p q x := by
  unfold outerGap innerGap Z b
  rw [ha, join_level hm]

/-- The uniform endpoint has h=1/3 and t₂=6. Recover the forced
trace by inverting the definition of the projected quadrupole. -/
def referenceSurface (c : Reference) (Ve He : ℝ → ℝ) : Surface where
  c := 4/9
  h := 1/3
  η := 3*(c.B (5/3)+2)
  t₂ := 6
  B₂ := 9*(c.Q (5/3) - Projection.F (5/3) (4/3) ((5/3+1)^2))
  Ve := Ve (5/3)
  He := He (5/3)

def delta (c : Reference) (Ve He : ℝ → ℝ) : ℝ :=
  (referenceSurface c Ve He).Qbar-1

theorem reference_admissible (c : Reference) {Ve He : ℝ → ℝ}
    (hv : 0 < Ve (5/3)) (hh : 0 < He (5/3)) :
    Admissible (referenceSurface c Ve He) := by
  have hb := c.pos.trans_le (c.floor (5/3) (by constructor <;> norm_num))
  constructor
  · norm_num [referenceSurface]
  · norm_num [referenceSurface]
  · dsimp only [referenceSurface]
    positivity
  · norm_num [referenceSurface]
  · exact hv
  · exact hh

theorem reference_matches (c : Reference) {Ve He : ℝ → ℝ}
    (hv : 0 < Ve (5/3)) (hh : 0 < He (5/3)) :
    Matches c Ve He (delta c Ve He) := by
  let r := referenceSurface c Ve He
  have hr : Admissible r := reference_admissible c hv hh
  have hc : r.c = (1-r.h^2)/2 := by norm_num [r, referenceSurface]
  have ha : r.A = 5/3 := by norm_num [r, referenceSurface, Surface.A, Surface.V]
  have hw : r.W = c.B (5/3)+2*(5/3) := by
    unfold Surface.W
    dsimp only [r, referenceSurface]
    ring
  have ht : r.T = (5/3+1)^2 := by norm_num [r, referenceSurface, Surface.T, Surface.V]
  have hq : r.Qp = c.Q (5/3) := by
    unfold Surface.Qp Surface.F
    rw [ha, ht, show r.V = 4/3 by norm_num [r, referenceSurface, Surface.V]]
    dsimp only [r, referenceSurface, Projection.F]
    ring
  have h := match_bare hr (delta c Ve He)
  rw [← surface_bare hr hc, hq, ha, hw, ht, show r.Qbar-1 = delta c Ve He by rfl,
    sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Linking the terminal traces to the vacuum matching convention. -/
structure Trace (p : Region.Path) (q Ve He : ℝ → ℝ) (R : ℝ) (x : Surface) : Prop where
  adm : Admissible x
  hc : x.c = (1-x.h^2)/2
  A : p.A R = x.A
  t : p.t R = x.V
  W : p.W R = x.W
  T : p.T R = x.T
  Q : q R = x.Qp
  Vext : Ve x.A = x.Ve
  Hext : He x.A = x.He

variable {p : Region.Path} {q Ve He : ℝ → ℝ} {R : ℝ} {x : Surface}

theorem Trace.gap (h : Trace p q Ve He R x) (δ : ℝ) :
    outerGap p q Ve He δ R = x.Qp - x.bareLevel δ := by
  unfold outerGap
  rw [h.Q, h.A, h.W, h.T, h.Vext, h.Hext, surface_bare h.adm h.hc]

theorem Trace.vacuum (h : Trace p q Ve He R x) : (p.A R)^2 - (p.t R)^2 = 1 := by
  have hc : x.h*x.V = x.c := mul_div_cancel₀ _ h.adm.h.ne'
  rw [h.A, h.t, Surface.A]
  linarith only [h.hc, hc]

end KerrGaps.Sharp
