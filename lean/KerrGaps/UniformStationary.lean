import KerrGaps.UniformForced
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Selection of the regular dipole branch

The derivative is positive at the center. A first contact with the
central value or the moving stationary root has the wrong orientation
for crossing. These two tests prove the qualitative reference inputs.
-/

noncomputable section
namespace KerrGaps.Sharp.Power
open Set

theorem at_zero (p : Seq) : series p 0 = p 0 := by
  have hp : HasSum (fun n => p n*(0:ℝ)^n) (p 0) := by
    apply (hasSum_ite_eq (0:ℕ) (p 0)).congr_fun
    intro n
    by_cases h : n = 0 <;> simp [h]
  exact hp.tsum_eq

theorem slope_zero (p : Seq) : slope p 0 = p 1 := by
  have hp : HasSum (fun n : ℕ => p n*((n:ℝ)*(0:ℝ)^(n-1))) (p 1) := by
    apply (hasSum_ite_eq (1:ℕ) (p 1)).congr_fun
    rintro (_|n)
    · simp
    cases n with
    | zero => simp
    | succ n => simp
  exact hp.tsum_eq

theorem b_start : slope bSeq 0 = 4*root/(7+2*root) := by
  rw [slope_zero]
  simpa [inner,b_zero] using b_step 0

def gap (x : ℝ) : ℝ := 2-(5-4*x)*series bSeq x-(series bSeq x)^2
def gapD (x : ℝ) : ℝ := 4*series bSeq x-(5-4*x+2*series bSeq x)*slope bSeq x

theorem gap_derivative {x : ℝ} (hx : |x| < 1/2) : HasDerivAt gap (gapD x) x := by
  have hd := (b_major.regular hx).1
  have hv := ((hasDerivAt_id' x).const_mul 4).const_sub 5
  apply ((((hv.fun_mul hd).const_sub 2).fun_sub (hd.fun_pow 2))).congr_deriv
  unfold gapD
  norm_num
  ring

theorem floor_test {F F' : ℝ → ℝ} {a x : ℝ} (hl : 0 ≤ x) (hu : x < 1/2)
    (start : a ≤ F 0)
    (reg : ∀ t, |t| < 1/2 → HasDerivAt F (F' t) t)
    (h : ∀ t, 0 ≤ t → t < 1/2 → F t = a → 0 < F' t) : a ≤ F x := by
  have hx (t : ℝ) (ht : t ∈ Icc 0 x) : |t| < 1/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt hu
  have hc : ContinuousOn (-F) (Icc 0 x) :=
    fun t ht => (reg t (hx t ht)).neg.continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ico 0 x) :
      HasDerivWithinAt (-F) (-F' t) (Ici t) t :=
    (reg t (hx _ (Ico_subset_Icc_self ht))).neg.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico 0 x) (he : -F t = -a) : -F' t < 0 :=
    neg_neg_of_pos (h t ht.1 (ht.2.trans hu) (neg_inj.mp he))
  exact neg_le_neg_iff.mp (image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun t => -F' t) (B := fun _ => -a) (B' := fun _ => 0) hc hd
    (neg_le_neg start) (fun t => hasDerivAt_const t (-a)) hb (right_mem_Icc.mpr hl))

theorem b_floor {x : ℝ} (hl : 0 ≤ x) (hu : x < 1/2) : root ≤ series bSeq x := by
  apply floor_test (F' := slope bSeq) hl hu (by rw [at_zero,b_zero])
    (fun _ hx => (b_major.regular hx).1)
  intro t ht hv he
  have hp := root_pos
  rcases ht.eq_or_lt with h|h
  · rw [← h,b_start]
    positivity
  have hh := b_equation (x := t) (by rwa [abs_of_pos h])
  rw [he] at hh
  have hf : 0 < 1-t := by linarith
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*t*(1-t))
  linarith only [hh,root_sq,mul_pos hp h]

theorem b_increasing {x : ℝ} (hl : 0 < x) (hu : x < 1/2) : 0 ≤ slope bSeq x := by
  have hg : 0 ≤ gap x := by
    apply floor_test (F' := gapD) hl.le hu _ (fun _ hx => gap_derivative hx)
    · intro t ht hv he
      have hp := root_pos
      rcases ht.eq_or_lt with h|h
      · rw [← h,gapD,b_start,at_zero,b_zero]
        field_simp
        linarith only [root_pos]
      have hh := b_equation (x := t) (by rwa [abs_of_pos h])
      have hf : 0 < 1-t := by linarith
      have hs : slope bSeq t = 0 := (mul_eq_zero.mp (hh.trans he)).resolve_left (by positivity)
      rw [gapD, hs, mul_zero, sub_zero]
      exact mul_pos (by norm_num) (root_pos.trans_le (b_floor h.le hv))
    · rw [gap,at_zero,b_zero]
      linarith only [root_sq]
  have hf : 0 < 1-x := by linarith
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*x*(1-x))
  rw [b_equation (x := x) (by rwa [abs_of_pos hl])]
  exact hg

end KerrGaps.Sharp.Power
