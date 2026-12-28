import KerrGaps.Comparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the bounded electric flux in the infinite past

The uniform segment has t = (A+1)/2. This also covers the stationary
geometry A = 3, t = 2 at the inner end of the free arcs.
-/

noncomputable section
namespace KerrGaps.Core

open Set

/-- The square of the gap times exp(2(x-a)/3) is nonincreasing.
A uniform bound extending to the infinite past forces a zero gap. -/
theorem past_zero {e k : ℝ → ℝ} {M R : ℝ}
    (hc : ContinuousOn e (Iic R)) (hb : ∀ x ≤ R, (e x)^2 ≤ M)
    (hd : ∀ x < R, HasDerivWithinAt e (k x * e x) (Ici x) x)
    (hk : ∀ x < R, k x ≤ -(1/3)) : e R = 0 := by
  by_contra hn
  have hp := sq_pos_of_ne_zero hn
  have hm := hp.trans_le (hb R le_rfl)
  let a := R - (3/2)*(M/(e R)^2)
  have ha : a ≤ R := sub_le_self _ (by positivity)
  let w := fun x => Real.exp ((2/3)*(x-a))
  let G := fun x => (e x)^2 * w x
  let dG := fun x => (2*k x + 2/3)*(e x)^2*w x
  have hw (x : ℝ) : HasDerivAt w (w x * (2/3)) x := by
    convert ((((hasDerivAt_id' x).sub_const a).const_mul (2/3)).exp) using 1
    simp [w]
  have cg : ContinuousOn G (Icc a R) :=
    ((hc.mono Icc_subset_Iic_self).pow 2).mul (fun x _ => (hw x).continuousAt.continuousWithinAt)
  have dg (x : ℝ) (hx : x ∈ Ico a R) : HasDerivWithinAt G (dG x) (Ici x) x := by
    convert ((hd x hx.2).fun_pow 2).fun_mul (hw x).hasDerivWithinAt using 1
    unfold dG
    norm_num
    ring
  have hg (x : ℝ) (hx : x ∈ Ico a R) : dG x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hk x hx.2]) (sq_nonneg _))
      (Real.exp_pos _).le
  have bound : G R ≤ M :=
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ => M) (B' := fun _ => 0)
      cg dg (by simpa [G, w] using hb a ha) continuousOn_const
      (fun x _ => hasDerivWithinAt_const x (Ici x) M) hg (right_mem_Icc.mpr ha)
  have harg : 2/3*(R-a) = M/(e R)^2 := by unfold a; ring
  unfold G w at bound
  rw [harg] at bound
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M/(e R)^2)) hp.le
  rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at he
  linarith

/-- Right-hand sides in logarithmic time on the uniform segment. -/
def rateA (A : ℝ) : ℝ := (A^2 - 1 - 2*((A+1)/2)^2)/A
def rateT (A T : ℝ) : ℝ := (4*((A+1)/2)^2 + A*T - T^2/((A+1)/2)^2)/A
def damping (A T : ℝ) : ℝ := (A - 4 - 4*T/(A+1)^2)/A

theorem difference_rate {A : ℝ} (ha : 0 < A) (T : ℝ) :
    rateT A T - 2*(A+1)*rateA A = damping A T * (T - (A+1)^2) := by
  unfold rateT rateA damping
  field_simp
  ring

theorem damping_bound {A T : ℝ} (ha : 0 < A) (hu : A ≤ 3) (ht : 0 ≤ T) :
    damping A T ≤ -(1/3) := by
  apply (div_le_iff₀ ha).mpr
  linarith only [hu, show 0 ≤ 4*T/(A+1)^2 by positivity]

/-- No limit for T is prescribed at the past endpoint. -/
theorem uniform_flux {A T : ℝ → ℝ} {R M : ℝ}
    (ca : ContinuousOn A (Iic R)) (ct : ContinuousOn T (Iic R))
    (ha : ∀ x ≤ R, 0 < A x ∧ A x ≤ 3) (ht : ∀ x ≤ R, 0 ≤ T x ∧ T x ≤ M)
    (da : ∀ x < R, HasDerivWithinAt A (rateA (A x)) (Ici x) x)
    (dt : ∀ x < R, HasDerivWithinAt T (rateT (A x) (T x)) (Ici x) x) :
    T R = (A R+1)^2 := by
  apply sub_eq_zero.mp
  refine past_zero (e := fun x => T x - (A x+1)^2) (M := (M+16)^2)
    (k := fun x => damping (A x) (T x))
    (ct.sub ((ca.add continuousOn_const).pow 2)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hl, hu⟩ := ha x hx
    obtain ⟨hp, hb⟩ := ht x hx
    exact sq_le_sq' (by nlinarith) (by nlinarith [sq_nonneg (A x+1)])
  · intro x hx
    rw [← difference_rate (ha x hx.le).1]
    convert (dt x hx).fun_sub (((da x hx).add_const 1).fun_pow 2) using 1
    norm_num
  · intro x hx
    exact damping_bound (ha x hx.le).1 (ha x hx.le).2 (ht x hx.le).1

theorem stationary_flux {T : ℝ → ℝ} {R M : ℝ}
    (ct : ContinuousOn T (Iic R)) (ht : ∀ x ≤ R, 0 ≤ T x ∧ T x ≤ M)
    (dt : ∀ x < R, HasDerivWithinAt T ((16 + 3*T x - (T x)^2/4)/3) (Ici x) x) :
    T R = 16 := by
  have da (x : ℝ) (_ : x < R) :
      HasDerivWithinAt (fun _ => (3:ℝ)) (rateA 3) (Ici x) x := by
    norm_num [rateA]
    exact hasDerivWithinAt_const x (Ici x) 3
  have dT (x : ℝ) (hx : x < R) :
      HasDerivWithinAt T (rateT 3 (T x)) (Ici x) x := by
    norm_num [rateT]
    exact dt x hx
  have h := uniform_flux continuousOn_const ct (fun _ _ => by norm_num) ht da dT
  norm_num at h
  exact h

end KerrGaps.Core
end
