import KerrGaps.PressureWitness
import KerrGaps.Pressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Validating the pressure comparison over the entire interval

The Horner estimate is an alternative to summation by parts. The exact
residual lists are evaluated by the same polynomial operations as in the
quadrupole signs. All interval endpoints are rational.
-/

noncomputable section
namespace KerrGaps.Pressure.Certificate

open Set Orthant

def ub : ℝ := 102758/104279
def value (p : List ℤ) (x : ℝ) : ℝ := horner (fun i : ℤ => (i : ℝ)) x p

theorem cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    value (a::p) x = a+x*value p x := rfl

theorem plus (p q : List ℤ) (x : ℝ) :
    value (add p q) x = value p x + value q x := integers.sum x p q

theorem times (p q : List ℤ) (x : ℝ) :
    value (mul p q) x = value p x * value q x := integers.product x p q

theorem derivative (p : List ℤ) (x : ℝ) :
    HasDerivAt (value p) (value (diff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a r ih =>
    rw [diff, plus, cons, Int.cast_zero, zero_add]
    convert (((hasDerivAt_id' x).fun_mul ih).const_add (a : ℝ)) using 1
    · funext y; exact cons a r y
    · simp

theorem denominator (p : List ℤ) (low : Bool) : 0 < (bound low p).2 := by
  induction p with
  | nil => exact Int.zero_lt_one
  | cons a r ih =>
    change 0 < 104279 * (bound low r).2
    exact mul_pos (by decide) ih

theorem lower (p : List ℤ) {x : ℝ} (hx : x ∈ Icc 0 ub) :
    ((bound true p).1 : ℝ) ≤ (bound true p).2 * value p x := by
  induction p with
  | nil => simp [bound, value, horner]
  | cons a r ih =>
    have h₀ : (↑(min 0 (bound true r).1) : ℝ) ≤ 0 := by
      exact_mod_cast min_le_left (0:ℤ) (bound true r).1
    have h₁ : (↑(min 0 (bound true r).1) : ℝ) ≤ (bound true r).2 * value r x :=
      le_trans (by exact_mod_cast min_le_right (0:ℤ) (bound true r).1) ih
    have h₂ : 104279*x ≤ 102758 := by
      unfold ub at hx
      linarith only [hx.2]
    rw [bound, cons]
    simp only [↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linarith only [mul_le_mul_of_nonpos_right h₂ h₀,
      mul_le_mul_of_nonneg_left h₁ hx.1]

theorem endpoint (p : List ℤ) :
    ((bound false p).1 : ℝ) = (bound false p).2 * value p ub := by
  induction p with
  | nil => simp [bound, value, horner]
  | cons a r ih =>
    rw [bound, cons]
    norm_num only [Bool.false_eq_true, ite_false, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [ih]
    unfold ub
    ring

theorem nonneg {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 ≤ (bound true p).1) : 0 ≤ value p x :=
  nonneg_of_mul_nonneg_right ((Int.cast_nonneg h).trans (lower p hx))
    (Int.cast_pos.mpr (denominator p true))

theorem positive {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 < (bound true p).1) : 0 < value p x :=
  pos_of_mul_pos_right ((Int.cast_pos.mpr h).trans_le (lower p hx))
    (Int.cast_pos.mpr (denominator p true)).le

theorem positive_at_right {p : List ℤ} (h : 0 < (bound false p).1) :
    0 < value p ub := by
  have hh : (0 : ℝ) < (bound false p).1 := Int.cast_pos.mpr h
  rw [endpoint] at hh
  exact pos_of_mul_pos_right hh (Int.cast_pos.mpr (denominator p false)).le

theorem positive_by_decrease {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 < (bound false p).1) (hd : 0 < (bound true (mul [-1] (diff p))).1) :
    0 < value p x := by
  have ha : AntitoneOn (value p) (Icc 0 ub) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ub)
      (fun y _ => (derivative p y).continuousAt.continuousWithinAt)
      (fun y _ => (derivative p y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(derivative p y).deriv]
    have hc := positive (interior_subset hy) hd
    rw [times] at hc
    have hh : value [-1] y = -1 := by simp [value, horner]
    rw [hh] at hc
    linarith only [hc]
  exact (positive_at_right h).trans_le (ha hx ⟨le_trans hx.1 hx.2, le_rfl⟩ hx.2)


def psiOf (p : List ℤ) (x : ℝ) : ℝ := value p x / scale
def psi := psiOf witness

theorem denom_pos : (0 : ℝ) < scale := Int.cast_pos.mpr scale_pos

theorem psi_deriv (p : List ℤ) (x : ℝ) :
    HasDerivAt (psiOf p) (psiOf (diff p) x) x := (derivative p x).div_const _

theorem psi_gt_one {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 < (bound true (add p [-scale])).1) : 1 < psiOf p x := by
  have ht := positive hx h
  rw [plus, show value [-scale] x = -scale by simp [value, horner]] at ht
  apply (lt_div_iff₀ denom_pos).mpr
  linarith only [ht]

theorem D_eq (p : List ℤ) (x : ℝ) :
    value (D p) x = (scale : ℝ)^2 * Dp x (psiOf p x) (psiOf (diff p) x) := by
  simp only [D, times, plus, cons, show ∀ y, value [] y = 0 from fun _ => rfl,
    Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  unfold psiOf Dp
  have hd := denom_pos
  field_simp
  ring

theorem J_eq (p : List ℤ) (x : ℝ) :
    value (J p) x = (scale : ℝ)^2 * Jp x (psiOf p x) := by
  simp only [J, times, plus, cons, show ∀ y, value [] y = 0 from fun _ => rfl,
    Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  unfold psiOf Jp
  have hd := denom_pos
  field_simp
  ring

theorem D_sign {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 ≤ (bound true (D p)).1) : 0 ≤ Dp x (psiOf p x) (psiOf (diff p) x) := by
  have h₀ := nonneg hx h
  rw [D_eq] at h₀
  exact nonneg_of_mul_nonneg_right h₀ (pow_pos denom_pos _)

theorem J_sign {p : List ℤ} {x : ℝ} (hx : x ∈ Icc 0 ub)
    (h : 0 < (bound false (J p)).1)
    (hd : 0 < (bound true (mul [-1] (diff (J p)))).1) :
    0 < Jp x (psiOf p x) := by
  have h₀ := positive_by_decrease hx h hd
  rw [J_eq] at h₀
  exact pos_of_mul_pos_right h₀ (sq_nonneg _)

/-- Concrete discharge of the polynomial premise of pressure_maximum. -/
theorem valid (x : ℝ) (hx : x ∈ Icc 0 ub) :
    HasDerivAt psi (psiOf (diff witness) x) x ∧ 1 < psi x ∧
    0 ≤ Dp x (psi x) (psiOf (diff witness) x) ∧ 0 < Jp x (psi x) :=
  ⟨psi_deriv witness x, psi_gt_one hx psi_lower, D_sign hx D_lower,
    J_sign hx J_lower J_decreases⟩

end KerrGaps.Pressure.Certificate
end
