import KerrGaps.LegendreSeries
import KerrGaps.Region

/-!
# Exact upper bounds on the exterior pair

All three truncations use the same summation-by-parts estimate.
The finite rational evaluations are reduced in the kernel.
-/

namespace KerrGaps.Legendre

open Finset

private def vTerm (j : ℕ) : ℚ := 6/(2*j+5)
private def hTerm (j : ℕ) : ℚ := 6/((2*j+3)*(2*j+5))

private def partialSum (a : ℕ → ℚ) (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | j+1 => partialSum a x j + a j*x^j

private def vEval (q : ℚ) (n : ℕ) : ℚ :=
  (1+q)^2 * (2-(1-q^2)*partialSum vTerm (q^2) n)
private def hEval (q : ℚ) (n : ℕ) : ℚ :=
  (1+q) * (2-(1-q^2)*partialSum hTerm (q^2) n)

private theorem partial_eq (a : ℕ → ℚ) (x : ℚ) (n : ℕ) :
    (partialSum a x n : ℝ) = ∑ j ∈ range n, (a j:ℝ)*(x:ℝ)^j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, sum_range_succ, Rat.cast_add, ih]
    push_cast
    rfl

private theorem vEval_eq (q : ℚ) (n : ℕ) : (vEval q n : ℝ) = vCap q n := by
  unfold vEval vCap cap aV
  push_cast
  rw [partial_eq]
  unfold vTerm
  push_cast
  rfl

private theorem hEval_eq (q : ℚ) (n : ℕ) : (hEval q n : ℝ) = hCap q n := by
  unfold hEval hCap cap aH
  push_cast
  rw [partial_eq]
  unfold hTerm
  push_cast
  rfl

private theorem cap_eval (q u v : ℚ) (n : ℕ) (hv : vEval q n < u) (hh : hEval q n < v) :
    vCap q n < u ∧ hCap q n < v := by
  rw [← vEval_eq, ← hEval_eq]
  exact ⟨Rat.cast_lt.mpr hv, Rat.cast_lt.mpr hh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem basic_finite :
    vCap (33/35) 10 < 5917/1000 ∧ hCap (33/35) 10 < 3726/1000 := by
  have h := cap_eval (33/35) (5917/1000) (3726/1000) 10 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem sharp_finite :
    vCap (94281/100000) 48 < 229/40 ∧ hCap (94281/100000) 48 < 3723/1000 := by
  have h := cap_eval (94281/100000) (229/40) (3723/1000) 48
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem energy_finite :
    vCap (763/1000) 24 < 86/25 ∧ hCap (763/1000) 24 < 25/8 := by
  have h := cap_eval (763/1000) (86/25) (25/8) 24 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

variable {A t V q : ℝ}

theorem basic (hq : 0 < q) (hu : q ≤ 33/35) :
    (0 < Ve q ∧ Ve q < 6) ∧ (0 < He q ∧ He q < 15/4) := by
  obtain ⟨⟨hv, hv'⟩, hh, hh'⟩ := envelope hq hu (by norm_num) 10
  exact ⟨⟨hv, hv'.trans_lt (basic_finite.1.trans (by norm_num))⟩,
    hh, hh'.trans_lt (basic_finite.2.trans (by norm_num))⟩

theorem sharp (hq : 0 < q) (hu : q ≤ 94281/100000) :
    (0 < Ve q ∧ Ve q < 229/40) ∧ (0 < He q ∧ He q < 3723/1000) := by
  obtain ⟨⟨hv, hv'⟩, hh, hh'⟩ := envelope hq hu (by norm_num) 48
  exact ⟨⟨hv, hv'.trans_lt sharp_finite.1⟩, hh, hh'.trans_lt sharp_finite.2⟩

theorem energy (hq : 0 < q) (hu : q ≤ 763/1000) :
    (0 < Ve q ∧ Ve q < 86/25) ∧ (0 < He q ∧ He q < 25/8) := by
  obtain ⟨⟨hv, hv'⟩, hh, hh'⟩ := envelope hq hu (by norm_num) 24
  exact ⟨⟨hv, hv'.trans_lt energy_finite.1⟩, hh, hh'.trans_lt energy_finite.2⟩

theorem q_bounds (g : Region.Geometry A t V) : 0 < V/A ∧ V/A < 94281/100000 := by
  have ha := zero_lt_one.trans g.low
  refine ⟨div_pos g.pos ha, (div_lt_iff₀ ha).mpr ?_⟩
  by_contra! h
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (94281/100000)*A) h 2
  have hh : A^2 < 9 := by nlinarith only [ha, g.high]
  linarith only [he, hh, g.vac]

/-- Basic rectangle for the joint comparison. -/
theorem joint_bounds (g : Region.Geometry A t V) :
    (0 ≤ Ve (V/A) ∧ Ve (V/A) ≤ 6) ∧ (0 ≤ He (V/A) ∧ He (V/A) ≤ 15/4) := by
  obtain ⟨hp, hu⟩ := q_bounds g
  obtain ⟨⟨a, b⟩, c, d⟩ := basic hp (hu.le.trans (by norm_num))
  exact ⟨⟨a.le, b.le⟩, c.le, d.le⟩

/-- Smaller rectangle for the strengthened unrestricted quadrupole gap. -/
theorem unrestricted_bounds (g : Region.Geometry A t V) :
    (0 ≤ Ve (V/A) ∧ Ve (V/A) ≤ 229/40) ∧ (0 ≤ He (V/A) ∧ He (V/A) ≤ 3723/1000) := by
  obtain ⟨hp, hu⟩ := q_bounds g
  obtain ⟨⟨a, b⟩, c, d⟩ := sharp hp hu.le
  exact ⟨⟨a.le, b.le⟩, c.le, d.le⟩

/-- Rectangle for the energy-dominant case. -/
theorem energy_bounds (g : Region.Geometry A t V) (hc : 104279*A^2 ≤ 499^2) :
    (0 ≤ Ve (V/A) ∧ Ve (V/A) ≤ 86/25) ∧ (0 ≤ He (V/A) ∧ He (V/A) ≤ 25/8) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := energy (q_bounds g).1 (g.energy_caps hc).2.2.le
  exact ⟨⟨a.le, b.le⟩, c.le, d.le⟩

end KerrGaps.Legendre
