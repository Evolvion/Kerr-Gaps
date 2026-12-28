import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vacuum readout of the spin quadrupole

The inputs are the surface traces and the two exterior basis coefficients.
The physical matching formulas are used as definitions. The results below
identify the two comparison gaps and show how their signs pass to the
observables. The final results concern the free dipole endpoint.
-/

noncomputable section
namespace KerrGaps.Matching

/-- At the surface, the vacuum lapse is h, and the tidal slope is t₂. -/
structure Surface where
  c : ℝ
  h : ℝ
  η : ℝ
  t₂ : ℝ
  B₂ : ℝ
  Ve : ℝ
  He : ℝ

/-- The sign inputs from the regular dragging and electric solutions
and the vacuum basis. No sign hypothesis on the forced trace B₂ is needed. -/
structure Admissible (x : Surface) : Prop where
  c : 0 < x.c
  h : 0 < x.h
  η : 0 < x.η
  t₂ : 0 ≤ x.t₂
  Ve : 0 < x.Ve
  He : 0 < x.He

namespace Surface

variable (x : Surface)

def V : ℝ := x.c / x.h
def A : ℝ := x.h + x.V
def T : ℝ := 2 * x.h * x.V^2 * x.t₂
def W : ℝ := x.h * (4 + x.η)
def F : ℝ := (2 * x.A + x.T) * (x.A - x.V) / 3 + x.T / (6 * x.V)
def Z : ℝ := x.c * (2 * (1 - x.c) - x.h^2 * x.t₂)
def Me : ℝ := (x.Ve + x.t₂ * x.He) / x.h^2
def Qp : ℝ := x.h^2 * x.B₂ + x.F

def Ibar : ℝ := x.η / (2 * x.c^3 * (x.η + 3))
def Lambda : ℝ := 8 * x.Z / (15 * x.c^6 * x.Me)
def Qbar : ℝ :=
  1 + 8 / (5 * x.Me) * (36 * x.B₂ / x.η^2 + 1 - x.t₂ * (1 + x.c))

def bareLevel (δ : ℝ) : ℝ :=
  x.F + (x.W - 4 * x.h)^2 / 36 * (x.t₂ * (1 + x.c) - 1 + 5 * δ * x.Me / 8)

def jointLevel (δ : ℝ) : ℝ := x.bareLevel δ + (x.W - x.h)^2 * x.Z / 27

def multiplier : ℝ := 5 * (x.W - 4 * x.h)^2 * x.Me / 288

end Surface

variable {x : Surface}

theorem exterior_pos (p : Admissible x) : 0 < x.Me :=
  div_pos (add_pos_of_pos_of_nonneg p.Ve (mul_nonneg p.t₂ p.He.le)) (pow_pos p.h 2)

theorem inertia_pos (p : Admissible x) : 0 < x.Ibar := by
  have hc := p.c
  have he := p.η
  unfold Surface.Ibar
  positivity

theorem multiplier_pos (p : Admissible x) : 0 < x.multiplier := by
  have hw : x.W - 4 * x.h = x.h * x.η := by unfold Surface.W; ring
  have hm := exterior_pos p
  have hh := p.h
  have he := p.η
  unfold Surface.multiplier
  rw [hw]
  positivity

/-- At a physical surface the bare level tests the spin excess alone. -/
theorem match_bare (p : Admissible x) (δ : ℝ) :
    x.Qp - x.bareLevel δ = x.multiplier * (x.Qbar - 1 - δ) := by
  have hm := (exterior_pos p).ne'
  have he := p.η.ne'
  unfold Surface.Qp Surface.bareLevel Surface.multiplier Surface.Qbar Surface.W
  field_simp
  ring

/-- The factor 1/27 gives the tidal contribution in the same normalization. -/
theorem tidal_term (p : Admissible x) :
    (x.W - x.h)^2 * x.Z / 27 = x.multiplier * (x.Lambda / x.Ibar^2) := by
  have hm := (exterior_pos p).ne'
  have he := p.η.ne'
  have hc := p.c.ne'
  have he3 : x.η + 3 ≠ 0 := by linarith [p.η]
  unfold Surface.multiplier Surface.Lambda Surface.Ibar Surface.W
  field_simp
  ring

theorem match_joint (p : Admissible x) (δ : ℝ) :
    x.Qp - x.jointLevel δ =
      x.multiplier * (x.Qbar - 1 - δ - x.Lambda / x.Ibar^2) := by
  unfold Surface.jointLevel
  rw [← sub_sub, match_bare p, tidal_term p, ← mul_sub]

theorem spin_bound (p : Admissible x) {δ : ℝ} (gap : x.bareLevel δ < x.Qp) :
    1 + δ < x.Qbar := by
  have hg := sub_pos.mpr gap
  rw [match_bare p] at hg
  linarith only [pos_of_mul_pos_right hg (multiplier_pos p).le]

theorem joint_bound (p : Admissible x) {δ : ℝ} (gap : x.jointLevel δ < x.Qp) :
    1 + x.Lambda / x.Ibar^2 + δ < x.Qbar := by
  have hg := sub_pos.mpr gap
  rw [match_joint p] at hg
  linarith only [pos_of_mul_pos_right hg (multiplier_pos p).le]

/-- The inertia formula in the slope variables, with c = (1-h²)/2. -/
def dipoleInertia (A B h : ℝ) : ℝ :=
  (B + 2*A - 4*h) / (2 * ((1 - h^2) / 2)^3 * (B + 2*A - h))

variable {A s h B : ℝ}

/-- Conversion between the frame-dragging and slope formulas for inertia. -/
theorem inertia_slope (p : Admissible x) (hc : x.c = (1 - x.h^2) / 2)
    (hw : B + 2*x.A = x.W) : x.Ibar = dipoleInertia x.A B x.h := by
  have hh := p.h
  have hc' := p.c
  have he := p.η
  unfold Surface.Ibar dipoleInertia
  rw [hw, ← hc]
  have hd : x.W - x.h = x.h * (x.η + 3) := by unfold Surface.W; ring
  rw [hd]
  unfold Surface.W
  field_simp
  ring

/-- Free contact and the vacuum relation single out the positive root. -/
theorem dipole_free_root (hh : 0 < h) (hb : 0 < B) (hl : A - s = h)
    (hv : A^2 - s^2 = 1) (contact : 2 / B - B = 3*s - A) : B = 2*h := by
  have hr : 1 / h = A + s := by
    apply (div_eq_iff hh.ne').mpr
    rw [← hl]
    nlinarith only [hv]
  have he : 2 / B - B = 1 / h - 2*h := by rw [contact, hr]; linarith
  have hz : (B - 2*h) * (1 + h*B) = 0 := by
    calc
      _ = (B*h) * ((1/h - 2*h) - (2/B - B)) := by field_simp; ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

theorem dipole_free_value (hh : 0 < h) (hu : h < 1) (hb : 0 < B)
    (hl : A - s = h) (hv : A^2 - s^2 = 1) (contact : 2 / B - B = 3*s - A) :
    dipoleInertia A B h = 4 / ((1 + 2*h^2) * (1 - h^2)^2) := by
  have hf : 0 < 1 - h^2 := by nlinarith
  have hs : h * (2*A) = 1 + h^2 := by rw [← hl]; nlinarith only [hv]
  have hr := dipole_free_root hh hb hl hv contact
  have hn : h * (B + 2*A - 4*h) = 1 - h^2 := by rw [hr]; nlinarith only [hs]
  have hd : h * (B + 2*A - h) = 1 + 2*h^2 := by rw [hr]; nlinarith only [hs]
  have hd' : 0 < B + 2*A - h :=
    pos_of_mul_pos_right (show 0 < h * (B + 2*A - h) by rw [hd]; positivity) hh.le
  unfold dipoleInertia
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  apply mul_left_cancel₀ hh.ne'
  rw [← mul_assoc, hn]
  calc
    _ = 4 * (2 * ((1 - h^2) / 2)^3) * (1 + 2*h^2) := by ring
    _ = _ := by rw [← hd]; ring

theorem dipole_free_gt_four (hh : 0 < h) (hu : h < 1) (hb : 0 < B)
    (hl : A - s = h) (hv : A^2 - s^2 = 1) (contact : 2 / B - B = 3*s - A) :
    4 < dipoleInertia A B h := by
  rw [dipole_free_value hh hu hb hl hv contact]
  have hf : 0 < 1 - h^2 := by nlinarith
  have hp : 0 < 3 - 2*h^2 := by linarith
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_pos (pow_pos hh 4) hp]

/-- Read the free contact equation directly at a physical vacuum surface. -/
theorem surface_free_dipole (p : Admissible x) (hc : x.c = (1 - x.h^2) / 2)
    (hb : 0 < B) (hw : B + 2*x.A = x.W)
    (contact : 2 / B - B + x.A - 2*x.V - (x.A^2 - 1) / x.V = 0) :
    x.Ibar = 4 / ((1 + 2*x.h^2) * (1 - x.h^2)^2) ∧ 4 < x.Ibar := by
  have hu : x.h < 1 := by nlinarith [p.c]
  have hl : x.A - x.V = x.h := by unfold Surface.A; ring
  have hvp : 0 < x.V := div_pos p.c p.h
  have hcV : x.h * x.V = x.c := by unfold Surface.V; field_simp [p.h.ne']
  have hv : x.A^2 - x.V^2 = 1 := by
    unfold Surface.A
    nlinarith only [hc, hcV]
  have hratio : (x.A^2 - 1) / x.V = x.V :=
    (div_eq_iff hvp.ne').mpr (by nlinarith only [hv])
  rw [hratio] at contact
  have hs : 2 / B - B = 3*x.V - x.A := by linarith only [contact]
  rw [inertia_slope p hc hw]
  exact ⟨dipole_free_value p.h hu hb hl hv hs, dipole_free_gt_four p.h hu hb hl hv hs⟩

end KerrGaps.Matching
end
