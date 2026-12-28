import KerrGaps.UniformForce

/-!
# The regular solution of the forced uniform equation

The coefficient of each new term is strictly positive. A coarse
majorant suffices to prove convergence at and beyond the join.
-/

noncomputable section
namespace KerrGaps.Sharp.Power
open Finset

def stepQ : (n : ℕ) → (∀ i, i < n → ℝ) → ℝ
  | 0, _ => source 0/(6+2*root)
  | n+1, f =>
    (source (n+1) + 2*n*f n (Nat.lt_succ_self n) -
      2*(inner bSeq (past f) n + bSeq (n+1)*f 0 (Nat.zero_lt_succ n)))/(2*n+8+2*root)

def qSeq (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℝ) n stepQ

theorem q_zero : qSeq 0 = source 0/(6+2*root) := by
  rw [qSeq, Nat.strongRecOn_eq]
  rfl

theorem q_step (n : ℕ) :
    qSeq (n+1) = (source (n+1) + 2*n*qSeq n -
      2*(inner bSeq qSeq n + bSeq (n+1)*qSeq 0))/(2*n+8+2*root) := by
  let f : ∀ i, i < n+1 → ℝ := fun i _ => qSeq i
  have he : ∀ i ≤ n, past f i = qSeq i := by
    intro i hi
    exact dite_eq_left (Nat.lt_succ_of_le hi)
  rw [qSeq, Nat.strongRecOn_eq]
  change (source (n+1) + 2*n*qSeq n - 2*(inner bSeq (past f) n +
      bSeq (n+1)*qSeq 0))/(2*n+8+2*root) = _
  rw [inner_eq (fun _ _ => rfl) he]

theorem q_major : Major qSeq 16384 := by
  intro n
  have hp := root_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hd : (0:ℝ) < 6+2*root := by positivity
      have hb := source_bound 0
      rw [q_zero, abs_div, abs_of_pos hd, div_le_iff₀ hd]
      norm_num only [Nat.cast_zero,pow_zero] at hb ⊢
      linarith
    | succ n =>
      have hd : (0:ℝ) < 2*n+8+2*root := by positivity
      have hi := inner_bound (n := n) (p := bSeq) (q := qSeq)
        (u := 3/8) (v := 16384) (fun i _ => b_major i)
        (fun i hi => ih i (Nat.lt_succ_of_le hi))
      have he := mul_le_mul (b_major (n+1)) (ih 0 (Nat.zero_lt_succ _))
        (abs_nonneg _) (by positivity)
      rw [q_step, abs_div, abs_of_pos hd, div_le_iff₀ hd]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left
        (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2))).trans
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)),abs_mul]
      have hm := mul_le_mul_of_nonneg_left (ih _ (Nat.lt_succ_self n))
        (by positivity : 0 ≤ 2*(n:ℝ))
      have hs := source_bound (n+1)
      simp only [pow_succ,pow_zero,Nat.cast_succ] at he hi hs ⊢
      linarith only [hm,hi,he,hs,show 0 < (2:ℝ)^n by positivity,
        show 0 ≤ (n:ℝ)*2^n by positivity, show 0 < root*2^n by positivity]

theorem q_coeff (n : ℕ) :
    drag qSeq n = source n - 6*qSeq n - 2*times bSeq qSeq n := by
  have hp := root_pos
  cases n with
  | zero =>
    have hh := (eq_div_iff (by positivity : 6+2*root ≠ 0)).mp q_zero
    simp [drag,degree,shift,times,b_zero]
    linarith only [hh]
  | succ n =>
    have hh := (eq_div_iff (by positivity : 2*(n:ℝ)+8+2*root ≠ 0)).mp (q_step n)
    rw [product_succ,b_zero]
    simp only [drag,degree,shift,Nat.cast_succ]
    linarith only [hh]

theorem q_equation {x : ℝ} (hx : |x| < 1/2) :
    2*x*(1-x)*slope qSeq x = -(6+2*series bSeq x)*series qSeq x +
      force x (series bSeq x) := by
  have h := q_major.sum hx
  have hr := ((force_series hx).sub (h.scale 6)).sub (((b_major.sum hx).product h).scale 2)
  have he : Sum (drag qSeq) x
      (force x (series bSeq x)-6*series qSeq x - 2*(series bSeq x*series qSeq x)) := by
    exact (show HasSum _ _ from hr).congr_fun (fun n => by rw [q_coeff])
  exact ((show HasSum _ _ from q_major.rate hx).unique he).trans (by ring)

end KerrGaps.Sharp.Power
