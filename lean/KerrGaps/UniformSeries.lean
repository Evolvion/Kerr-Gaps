import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real power series for the uniform reference

A common majorant C·2ⁿ suffices throughout |x| < 1/2. Products use the
absolutely convergent Cauchy product. Differentiation uses a slightly
larger interval than the evaluation point.
-/

noncomputable section
namespace KerrGaps.Sharp.Power

open Set Finset

abbrev Seq := ℕ → ℝ
def Major (p : Seq) (M : ℝ) : Prop := ∀ n : ℕ, |p n| ≤ M*2^n
def Sum (p : Seq) (x v : ℝ) : Prop := HasSum (fun n => p n*x^n) v
def series (p : Seq) (x : ℝ) := ∑' n, p n*x^n
def slope (p : Seq) (x : ℝ) := ∑' n, p n*((n:ℝ)*x^(n-1))
def times (p q : Seq) (n : ℕ) := ∑ j ∈ range (n+1), p j*q (n-j)
def degree (p : Seq) (n : ℕ) := (n:ℝ)*p n
def shift (p : Seq) : Seq
  | 0 => 0
  | k+1 => p k
def const (r : ℝ) : Seq := fun n => if n = 0 then r else 0
def drag (p : Seq) : Seq := fun n => 2*(degree p n - shift (degree p) n)

variable {p q : Seq} {x y z M : ℝ}

theorem Sum.add (a : Sum p x y) (b : Sum q x z) :
    Sum (fun n => p n + q n) x (y+z) := by
  unfold Sum at *
  exact (a.add b).congr_fun (fun _ => add_mul _ _ _)

theorem Sum.sub (a : Sum p x y) (b : Sum q x z) :
    Sum (fun n => p n - q n) x (y-z) := by
  unfold Sum at *
  exact (a.sub b).congr_fun (fun _ => sub_mul _ _ _)

theorem Sum.scale (a : Sum p x y) (r : ℝ) :
    Sum (fun n => r*p n) x (r*y) := by
  unfold Sum at *
  exact (a.mul_left r).congr_fun (fun _ => mul_assoc _ _ _)

theorem Sum.shifted (a : Sum p x y) : Sum (shift p) x (x*y) := by
  unfold Sum at *
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, shift, zero_mul, sub_zero, pow_succ]
  exact (a.mul_left x).congr_fun (fun _ => by ring)

theorem constant (x r : ℝ) : Sum (const r) x r := by
  exact (hasSum_ite_eq (0:ℕ) r).congr_fun (by
    intro n
    by_cases h : n = 0 <;> simp [const, h])

theorem Sum.product (a : Sum p x y) (b : Sum q x z) : Sum (times p q) x (y*z) := by
  unfold Sum at *
  have ha := a.summable.abs
  have hb := b.summable.abs
  simp only [← Real.norm_eq_abs] at ha hb
  rw [← a.tsum_eq, ← b.tsum_eq]
  apply (hasSum_sum_range_mul_of_summable_norm ha hb).congr_fun
  intro n
  unfold times
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = p j*q (n-j) * (x^j * x^(n-j)) := by rw [← pow_add, he]
    _ = _ := by ring

theorem Major.sum (hp : Major p M) (hx : |x| < 1/2) : Sum p x (series p x) := by
  have hg := summable_geometric_of_lt_one (show 0 ≤ 2*|x| by positivity)
    (show 2*|x| < 1 by linarith)
  apply Summable.hasSum
  apply (hg.mul_left M).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp n) (by positivity)

private theorem Major.uniform (hp : Major p M) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (h : t ∈ Ioo (-r) r) (n : ℕ) :
    ‖p n*((n:ℝ)*t^(n-1))‖ ≤ (M/r)*((n:ℝ)*(2*r)^n) := by
  have ht := (abs_lt.mpr h).le
  have hm := le_trans (abs_nonneg _) (hp n)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  refine le_trans (mul_le_mul (hp n)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (Nat.cast_nonneg _))
    (by positivity) hm) ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, mul_pow]
    apply le_of_eq
    field_simp

theorem Major.regular (hp : Major p M) (hx : |x| < 1/2) :
    HasDerivAt (series p) (slope p x) x ∧ Sum (degree p) x (x*slope p x) := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr₀ := (abs_nonneg x).trans_lt hxr
  have hr₁ : ‖2*r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith
  have hsum : Summable (fun n : ℕ => M/r*((n:ℝ)*(2*r)^n)) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hr₁).mul_left (M/r)
  have he : x ∈ Ioo (-r) r := abs_lt.mp hxr
  constructor
  · refine hasDerivAt_tsum_of_isPreconnected (g := fun n t => p n*t^n)
      (g' := fun n t => p n*((n:ℝ)*t^(n-1))) hsum isOpen_Ioo
      isPreconnected_Ioo ?_ (fun n t h => hp.uniform hr₀ h n) he
      (show HasSum _ _ from hp.sum hx).summable he
    intro n t _
    simpa using ((hasDerivAt_id' t).fun_pow n).const_mul (p n)
  · have hs : Summable (fun n : ℕ => p n*((n:ℝ)*x^(n-1))) :=
      hsum.of_norm_bounded (hp.uniform hr₀ he)
    apply (hs.hasSum.mul_left x).congr_fun
    intro n
    cases n with
    | zero => simp [degree]
    | succ n => simp only [degree, pow_succ, Nat.succ_sub_one]; ring

theorem Major.rate (hp : Major p M) (hx : |x| < 1/2) :
    Sum (drag p) x (2*x*(1-x)*slope p x) := by
  have h := (hp.regular hx).2
  rw [show 2*x*(1-x)*slope p x = 2*(x*slope p x - x*(x*slope p x)) by ring]
  exact (h.sub h.shifted).scale 2

end KerrGaps.Sharp.Power
