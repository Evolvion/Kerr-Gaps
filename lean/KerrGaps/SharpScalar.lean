import KerrGaps.LegendreDerivative

/-!
# Scalar matching at the uniform endpoint

The exterior normalization at the join reduces to a single logarithm.
A one-sided logarithm estimate is enough to place the matched excess in
the range of the fixed-level certificate.
-/

noncomputable section
namespace KerrGaps.Sharp

open Set Matching Legendre

theorem scalar_log_three : Real.log 3 < 54931/50000 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _
    (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 54931/50000) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem scalar_basis :
    9*(vA (5/3)+6*hA (5/3)) = 243/256*(308-81*Real.log 3) := by
  have ha : (1:ℝ) < 5/3 := by norm_num
  have hv : V (5/3) = 4/3 := by nlinarith only [V_pos ha, V_square ha]
  have hl : Real.log 9 = 2*Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  rw [vA_eq ha, hA_eq ha, hv]
  norm_num [Ve, He, Q₁, Q₂, logRatio, hl]
  ring

theorem scalar_Me (c : Reference) :
    (referenceSurface c vA hA).Me = 243/256*(308-81*Real.log 3) := by
  rw [← scalar_basis]
  dsimp only [Surface.Me, referenceSurface]
  ring

theorem scalar_identity (c : Reference) :
    delta c vA hA = 2048/(1215*(308-81*Real.log 3)) *
      (36*(c.Q (5/3)-166/81)/(c.B (5/3)+2)^2-23/3) := by
  unfold delta Surface.Qbar
  rw [scalar_Me]
  dsimp only [referenceSurface, Projection.F]
  rw [show (3*(c.B (5/3)+2))^2 = 9*(c.B (5/3)+2)^2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem join_dipole_bounds (c : Reference) :
    1/3 < c.B (5/3) ∧ c.B (5/3) < 5/8 := by
  have h : (5/3 : ℝ) ∈ Ioo (1 : ℝ) 3 := by constructor <;> norm_num
  have hb := Coupling.reference_bounds (s := (5/3:ℝ)+1) (by norm_num) (by norm_num)
    c.pos c.root (c.floor _ h) (c.decreasing _ h) (c.coupling_eq h)
  exact ⟨hb.1, hb.2.1⟩

/-- The upper test only needs B from below and Q from above.
The much weaker lower test uses B<5/8 from the reference equations. -/
theorem scalar_strict (c : Reference)
    (hB : 452685/1000000 ≤ c.B (5/3))
    (hQlo : 18/5 ≤ c.Q (5/3)) (hQhi : c.Q (5/3) ≤ 3791715/1000000) :
    0 < delta c vA hA ∧ delta c vA hA < 21243/1000000 := by
  obtain ⟨hl,hu⟩ := join_dipole_bounds c
  have hb : 0 < c.B (5/3)+2 := by linarith only [hl]
  have hs := pow_pos hb 2
  have he : 0 < 1215*(308-81*Real.log 3) := by linarith only [scalar_log_three]
  rw [scalar_identity]
  constructor
  · apply mul_pos (div_pos (by norm_num) he)
    apply sub_pos.mpr
    apply (lt_div_iff₀ hs).mpr
    have h := pow_le_pow_left₀ hb.le (add_le_add_left hu.le 2) 2
    linarith only [h, hQlo]
  · have hh : 36*(c.Q (5/3)-166/81)/(c.B (5/3)+2)^2 ≤
        36*(3791715/1000000-166/81)/(452685/1000000+2)^2 := by
      apply (div_le_div_iff₀ hs (by norm_num)).mpr
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 452685/1000000+2)
        (add_le_add_left hB 2) 2
      linarith only [h, hQhi]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ he).mpr
    linarith only [hh, scalar_log_three]

theorem scalar (c : Reference)
    (hB : 452685/1000000 ≤ c.B (5/3))
    (hQlo : 18/5 ≤ c.Q (5/3)) (hQhi : c.Q (5/3) ≤ 3791715/1000000) :
    0 ≤ delta c vA hA ∧ delta c vA hA ≤ 21243/1000000 := by
  obtain ⟨h₀,h₁⟩ := scalar_strict c hB hQlo hQhi
  exact ⟨h₀.le,h₁.le⟩

end KerrGaps.Sharp
