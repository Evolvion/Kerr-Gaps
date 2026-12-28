import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed axial comparison

The rates below are multiplied by A. The parameter σ is real with σ² = 1.
The same square controls the rotational dipole and both magnetic families.
The reference contact vanishes at s. For a ceiling we retain its linear cost.
-/

noncomputable section
namespace KerrGaps.Axial

/-- Negative of the scaled radial rate of A. -/
def delta (A t : ℝ) : ℝ := 2*t^2 - A^2 + 1

/-- Scaled radial rate of the projected slope. -/
def rate (σ n A b t : ℝ) : ℝ := n + ((2*σ-1)*A - 4*σ*t)*b - b^2

/-- Signed rate of departure from a reference with value B and derivative dB. -/
def contact (σ n A B dB t : ℝ) : ℝ := σ * (rate σ n A B t + delta A t * dB)

/-- The first variation at contact, up to a nonzero factor. -/
def H (σ n A B s : ℝ) : ℝ :=
  σ * (n/B - B + (2*σ-1)*A) - 2*s - (A^2-1)/s

/-- On a free arc the scaled radial rate of s equals sK. -/
def K (σ n A B s : ℝ) : ℝ := n/B + B + 2*A - (2-σ)*s

/-- The exact signed gap equation before dividing by A. -/
theorem gap_identity (σ n A b B dB t : ℝ) :
    σ * (rate σ n A b t - dB * (-delta A t)) =
      ((2*σ-1)*A - 4*σ*t - b - B) * (σ*(b-B)) + contact σ n A B dB t := by
  unfold contact rate
  ring

/-- The same identity in logarithmic time. -/
theorem gap_identity_div (σ n A b B dB t : ℝ) :
    σ * (rate σ n A b t / A - dB * (-delta A t / A)) =
      ((2*σ-1)*A - 4*σ*t - b - B) / A * (σ*(b-B)) +
        contact σ n A B dB t / A := by
  rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc, gap_identity σ n A b B dB t]
  ring

variable {σ n A B dB s t : ℝ}

/-- A zero contact determines the signed slope of the reference. -/
theorem contact_slope (hσ : σ^2 = 1) (hB : 0 < B) (hs : 0 < s)
    (hΔ : 0 < delta A s) (hcontact : contact σ n A B dB s = 0) :
    σ*dB = B/s - B*H σ n A B s / delta A s := by
  have hr : B * H σ n A B s = σ * rate σ n A B s + B/s * delta A s := by
    have h₁ : B * (n/B) = n := mul_div_cancel₀ _ hB.ne'
    have h₂ : B/s * (2*s^2) = 2*B*s := by field_simp
    have h₃ : B * ((A^2-1)/s) = B/s * (A^2-1) := by ring
    unfold H rate delta
    linear_combination σ * h₁ + 4*B*s * hσ - h₂ - h₃
  apply mul_right_cancel₀ hΔ.ne'
  rw [sub_mul, div_mul_cancel₀ _ hΔ.ne', hr]
  unfold contact at hcontact
  linear_combination hcontact

/-- Exact contact identity, including the term at a constrained endpoint. -/
theorem contact_square (hσ : σ^2 = 1) (hB : 0 < B) (hs : 0 < s)
    (hΔ : 0 < delta A s) (hcontact : contact σ n A B dB s = 0) (t : ℝ) :
    contact σ n A B dB t =
      2*B/s * (t-s)^2 + 2*B*H σ n A B s / delta A s * (s^2-t^2) := by
  have hd : contact σ n A B dB t =
      contact σ n A B dB s + 4*B*(s-t) + 2*(σ*dB)*(t^2-s^2) := by
    unfold contact rate delta
    linear_combination 4*B*(s-t) * hσ
  rw [hd, hcontact, contact_slope hσ hB hs hΔ hcontact]
  field_simp
  ring

/-- The free arc and the ceiling case give the same quadratic lower bound. -/
theorem contact_lower_bound (hσ : σ^2 = 1) (hB : 0 < B) (hs : 0 < s)
    (hΔ : 0 < delta A s) (hcontact : contact σ n A B dB s = 0)
    (ht : 0 ≤ t) (hopt : H σ n A B s = 0 ∨ (0 ≤ H σ n A B s ∧ t ≤ s)) :
    2*B/s * (t-s)^2 ≤ contact σ n A B dB t := by
  rw [contact_square hσ hB hs hΔ hcontact]
  apply le_add_of_nonneg_right
  rcases hopt with he | ⟨he, hts⟩
  · simp [he]
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ht hts 2))

/-- The pointwise sign needed for differential comparison on any physical orbit. -/
theorem contact_nonneg (hσ : σ^2 = 1) (hB : 0 < B) (hs : 0 < s)
    (hΔ : 0 < delta A s) (hcontact : contact σ n A B dB s = 0)
    (ht : 0 ≤ t) (hopt : H σ n A B s = 0 ∨ (0 ≤ H σ n A B s ∧ t ≤ s)) :
    0 ≤ contact σ n A B dB t :=
  le_trans (by positivity) (contact_lower_bound hσ hB hs hΔ hcontact ht hopt)

/-- Equality in the pointwise sign forces the reference input. -/
theorem contact_eq_zero_iff (hσ : σ^2 = 1) (hB : 0 < B) (hs : 0 < s)
    (hΔ : 0 < delta A s) (hcontact : contact σ n A B dB s = 0)
    (ht : 0 ≤ t) (hopt : H σ n A B s = 0 ∨ (0 ≤ H σ n A B s ∧ t ≤ s)) :
    contact σ n A B dB t = 0 ↔ t = s := by
  constructor
  · intro he
    by_contra hne
    have hpos : 0 < 2*B/s * (t-s)^2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hl := contact_lower_bound hσ hB hs hΔ hcontact ht hopt
    exact (ne_of_gt (hpos.trans_le hl)) he
  · rintro rfl
    exact hcontact

/-- Differentiate H along a reference in the A coordinate.
The last two terms give the forcing on an increasing ceiling. -/
theorem ceiling_transport {B s : ℝ → ℝ} {ds : ℝ}
    (hB' : HasDerivAt B dB A) (hs' : HasDerivAt s ds A)
    (hσ : σ^2 = 1) (hB : 0 < B A) (hs : 0 < s A)
    (hΔ : 0 < delta A (s A)) (hcontact : contact σ n A (B A) dB (s A) = 0) :
    HasDerivAt (fun x => H σ n x (B x) (s x))
      ((1+n/(B A)^2) * (B A * H σ n A (B A) (s A) / delta A (s A)) -
        K σ n A (B A) (s A) / s A - ds * delta A (s A) / (s A)^2) A := by
  have hrate :
      (1+n/(B A)^2) * (B A * H σ n A (B A) (s A) / delta A (s A)) -
        K σ n A (B A) (s A) / s A - ds * delta A (s A) / (s A)^2 =
      -(1+n/(B A)^2) * (σ*dB) + (2-σ) - 2*A/s A - ds * delta A (s A) / (s A)^2 := by
    rw [contact_slope hσ hB hs hΔ hcontact]
    unfold K
    field_simp
    ring
  rw [hrate]
  have hA := hasDerivAt_id' A
  have h₁ := (((hasDerivAt_const A n).fun_div hB' hB.ne').fun_sub hB').fun_add
    (hA.const_mul (2*σ-1))
  have h₂ := ((hA.fun_pow 2).sub_const 1).fun_div hs' hs.ne'
  unfold H
  convert (((h₁.const_mul σ).fun_sub (hs'.const_mul 2)).fun_sub h₂) using 1
  unfold delta
  norm_num
  field_simp
  linear_combination -2 * (B A)^2 * (s A)^2 * hσ

end KerrGaps.Axial
