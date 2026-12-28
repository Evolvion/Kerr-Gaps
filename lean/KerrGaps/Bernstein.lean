import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Tensor Bernstein sign criteria

The numerical checks provide the coefficient hypotheses. The middle
coordinate u is the one subdivided in the control calculation.
-/

noncomputable section
namespace KerrGaps.Bernstein

open Finset Set

def weight (n i : ℕ) (x : ℝ) : ℝ :=
  x^i * (1-x)^(n-i) * (n.choose i : ℝ)

theorem partition (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n+1), weight n i x = 1 := by
  unfold weight
  rw [← add_pow, add_sub_cancel, one_pow]

theorem weight_nonneg (n i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ weight n i x := by
  unfold weight
  exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (by positivity)

def eval (n : ℕ) (x : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), weight n i x * c i

theorem eval_nonneg {n : ℕ} {x : ℝ} {c : ℕ → ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hc : ∀ i ≤ n, 0 ≤ c i) : 0 ≤ eval n x c :=
  sum_nonneg fun i hi => mul_nonneg (weight_nonneg n i hx)
    (hc i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem eval_positive {n : ℕ} {x : ℝ} {c : ℕ → ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hc : ∀ i ≤ n, 0 < c i) : 0 < eval n x c := by
  have hw : ∃ i ∈ range (n+1), 0 < weight n i x := by
    by_contra! h
    have hn := sum_nonpos h
    rw [partition] at hn
    exact one_pos.not_ge hn
  obtain ⟨i, hi, hp⟩ := hw
  exact sum_pos' (fun j hj => mul_nonneg (weight_nonneg n j hx)
    (hc j (Nat.le_of_lt_succ (mem_range.mp hj))).le)
    ⟨i, hi, mul_pos hp (hc i (Nat.le_of_lt_succ (mem_range.mp hi)))⟩

/-- Ordinary tensor product of the three one-dimensional Bernstein sums. -/
def tensor (m n p : ℕ) (s u v : ℝ) (c : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  eval m s fun i => eval n u fun j => eval p v (c i j)

variable {m n p : ℕ} {s u v : ℝ} {c : ℕ → ℕ → ℕ → ℝ}

theorem tensor_positive (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i ≤ m, ∀ j ≤ n, ∀ k ≤ p, 0 < c i j k) :
    0 < tensor m n p s u v c :=
  eval_positive hs fun i hi => eval_positive hu fun j hj =>
    eval_positive hv (hc i hi j hj)

/-- Zeros are allowed on the last u face. For u<1 the j=0 term has
strictly positive weight, even on the remaining four boundary faces. -/
theorem tensor_positive_before_face (hn : 0 < n)
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i ≤ m, ∀ j ≤ n, ∀ k ≤ p, 0 ≤ c i j k)
    (hp : ∀ i ≤ m, ∀ j < n, ∀ k ≤ p, 0 < c i j k) :
    0 < tensor m n p s u v c := by
  apply eval_positive hs
  intro i hi
  have hw : 0 < weight n 0 u := by
    simpa [weight] using pow_pos (sub_pos.mpr hu.2) n
  exact sum_pos' (fun j hj => mul_nonneg (weight_nonneg n j (Ico_subset_Icc_self hu))
    (eval_nonneg hv (hc i hi j (Nat.le_of_lt_succ (mem_range.mp hj)))))
    ⟨0, by simp, mul_pos hw (eval_positive hv (hp i hi 0 hn))⟩

end KerrGaps.Bernstein
