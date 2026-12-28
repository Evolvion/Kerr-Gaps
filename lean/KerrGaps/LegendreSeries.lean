import KerrGaps.Legendre

/-!
# Series and monotone upper approximants

For each exterior function a_j is the deficit from the limiting
coefficient 2. Dropping every deficit starting at n is an upper
bound. A finite summation by parts proves monotonicity in q.
-/

noncomputable section
namespace KerrGaps.Legendre

open Finset

variable {q Q' : ℝ}

def aV (j : ℕ) : ℝ := 6/(2*j+5)
def aH (j : ℕ) : ℝ := 6/((2*j+3)*(2*j+5))

theorem rem₃_sum (hq : 0 < q) (hu : q < 1) :
    HasSum (fun j : ℕ => (q^2)^j/(2*j+3)) (rem₃ q) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_pos hq).trans_lt hu)
  have he := ((hasSum_nat_add_iff' 1).mpr hs).div_const (2*q^3)
  convert he using 1
  · funext j
    push_cast
    rw [show 2*(j+1)+1 = 2*j+3 by omega, pow_add, pow_mul]
    field_simp
    ring
  · unfold rem₃ oddLog
    norm_num

theorem rem₅_sum (hq : 0 < q) (hu : q < 1) :
    HasSum (fun j : ℕ => (q^2)^j/(2*j+5)) (rem₅ q) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_pos hq).trans_lt hu)
  have he := ((hasSum_nat_add_iff' 2).mpr hs).div_const (2*q^5)
  convert he using 1
  · funext j
    push_cast
    rw [show 2*(j+2)+1 = 2*j+5 by omega, pow_add, pow_mul]
    field_simp
    ring
  · unfold rem₅ oddLog
    norm_num [Finset.sum_range_succ]
    ring

theorem aV_sum (hq : 0 < q) (hu : q < 1) :
    HasSum (fun j : ℕ => aV j*(q^2)^j) (6*rem₅ q) := by
  convert (rem₅_sum hq hu).mul_left 6 using 1
  funext j
  unfold aV
  ring

theorem aH_sum (hq : 0 < q) (hu : q < 1) :
    HasSum (fun j : ℕ => aH j*(q^2)^j) (3*(rem₃ q-rem₅ q)) := by
  convert ((rem₃_sum hq hu).sub (rem₅_sum hq hu)).mul_left 3 using 1
  funext j
  unfold aH
  field_simp
  ring

def cap (a : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  2-(1-q^2)*∑ j ∈ range n, a j*(q^2)^j

variable {a : ℕ → ℝ} {S : ℝ}

/-- The two sums in the paper with coefficients approaching 2. -/
theorem exterior_series (hq : 0 < q) (hu : q < 1) :
    HasSum (fun j : ℕ => (2-aV j)*(q^2)^j) (Ve q / ((1+q)^2*(1-q^2))) ∧
    HasSum (fun j : ℕ => (2-aH j)*(q^2)^j) (He q / ((1+q)*(1-q^2))) := by
  have hr : q^2 < 1 := by nlinarith
  have hf := sub_pos.mpr hr
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg q) hr).mul_left 2
  rw [Ve_formula hq hu, He_formula hq hu]
  constructor
  · convert hg.sub (aV_sum hq hu) using 1
    · funext j; ring
    · field_simp
  · convert hg.sub (aH_sum hq hu) using 1
    · funext j; ring
    · field_simp

structure Coeff (a : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < a j
  dec : ∀ j, a (j+1) ≤ a j
  first : a 0 < 2

theorem coeffV : Coeff aV := by
  refine ⟨fun j => by unfold aV; positivity, ?_, by norm_num [aV]⟩
  intro j
  unfold aV
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  linarith

theorem coeffH : Coeff aH := by
  refine ⟨fun j => by unfold aH; positivity, ?_, by norm_num [aH]⟩
  intro j
  unfold aH
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) j]

theorem cap_step (a : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    cap a q (n+1)-a (n+1)*(q^2)^(n+1) =
      (cap a q n-a n*(q^2)^n)+(a n-a (n+1))*(q^2)^(n+1) := by
  unfold cap
  rw [sum_range_succ]
  ring

theorem cap_mono (ha : Coeff a) (hq : 0 ≤ q) (hu : q ≤ Q') (n : ℕ) :
    cap a q n ≤ cap a Q' n := by
  have hp (m : ℕ) : (q^2)^m ≤ (Q'^2)^m :=
    pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hq hu _) _
  have he : cap a q n-a n*(q^2)^n ≤ cap a Q' n-a n*(Q'^2)^n := by
    induction n with
    | zero => simp [cap]
    | succ n ih =>
      rw [cap_step, cap_step]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (hp _) (sub_nonneg.mpr (ha.dec n)))
  linarith only [he, mul_le_mul_of_nonneg_left (hp n) (ha.pos n).le]

theorem truncation (ha : Coeff a) (hq : 0 < q) (hu : q < 1)
    (hs : HasSum (fun j : ℕ => a j*(q^2)^j) S) (n : ℕ) :
    0 < 2-(1-q^2)*S ∧ 2-(1-q^2)*S ≤ cap a q n := by
  have hr : q^2 < 1 := by nlinarith
  have hf := sub_pos.mpr hr
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg q) hr).mul_left (a 0)
  have h₀ : ∀ j : ℕ, a j ≤ a 0 := fun j => antitone_nat_of_succ_le ha.dec (Nat.zero_le j)
  have he : S ≤ a 0 * (1-q^2)⁻¹ := hasSum_le
    (fun j => mul_le_mul_of_nonneg_right (h₀ j) (by positivity)) hs hg
  have hn : ∀ j : ℕ, 0 ≤ a j*(q^2)^j :=
    fun j => mul_nonneg (ha.pos j).le (by positivity)
  constructor
  · rw [← div_eq_mul_inv] at he
    linarith only [(le_div_iff₀ hf).mp he, ha.first]
  · unfold cap
    have hu' : ∑ j ∈ range n, a j*(q^2)^j ≤ S := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum (range n) (fun j _ => hn j)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hu' hf.le) _


def vCap (q : ℝ) (n : ℕ) : ℝ := (1+q)^2*cap aV q n
def hCap (q : ℝ) (n : ℕ) : ℝ := (1+q)*cap aH q n

/-- Rational upper evaluations need only be made at the upper endpoint. -/
theorem envelope (hq : 0 < q) (hu : q ≤ Q') (h₁ : Q' < 1) (n : ℕ) :
    (0 < Ve q ∧ Ve q ≤ vCap Q' n) ∧ (0 < He q ∧ He q ≤ hCap Q' n) := by
  have ht := hu.trans_lt h₁
  have hv := truncation coeffV hq ht (aV_sum hq ht) n
  have hh := truncation coeffH hq ht (aH_sum hq ht) n
  have hp := add_le_add_right hu (1:ℝ)
  rw [Ve_formula hq ht, He_formula hq ht]
  exact ⟨⟨mul_pos (by positivity) hv.1,
    mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2)
      (hv.2.trans (cap_mono coeffV hq.le hu n)) hv.1.le (sq_nonneg _)⟩,
    ⟨mul_pos (by positivity) hh.1, mul_le_mul hp
      (hh.2.trans (cap_mono coeffH hq.le hu n)) hh.1.le (by linarith)⟩⟩

end KerrGaps.Legendre
end
