import KerrGaps.UniformBounds

/-!
# Decimal enclosures at the limiting uniform sphere

These estimates certify the endpoints printed in Appendix A with the
degree-48 witnesses and the singular error bound, independently of the
degree-64 calculation in the companion scripts. All displayed decimals
are expressed as ratios of integers.
-/

noncomputable section
namespace KerrGaps.Uniform.Digits

open Set Matching Sharp Sharp.Tube Sharp.Power Legendre

theorem dipole :
    star.B (5/3) ∈ Icc (452690340132328303204/10^21) (452690340132328303205/10^21) := by
  have hp := bound star zero_offset join_coord b_join
  change _ ≤ Bhat star (5/3) ∧ Bhat star (5/3) ≤ _ at hp
  norm_num [Enclosure.scale] at hp
  have he := abs_le.mp (b_error star (by constructor <;> norm_num : (5/3 : ℝ) ∈ domain))
  rw [bError,coord] at he
  constructor <;> linarith only [hp.1,hp.2,he.1,he.2]

theorem projected :
    star.Q (5/3) ∈ Icc (379170734191915112762/10^20) (379170734191915112765/10^20) := by
  have hp := bound star zero_offset join_coord q_join
  change _ ≤ Qhat star (5/3) ∧ Qhat star (5/3) ≤ _ at hp
  norm_num [Enclosure.scale] at hp
  have he := abs_le.mp (q_error star bounded (by constructor <;> norm_num : (5/3 : ℝ) ∈ domain))
  rw [qError,coord] at he
  constructor <;> linarith only [hp.1,hp.2,he.1,he.2]

set_option maxHeartbeats 1500000 in
theorem logarithm :
    Real.log 3 ∈ Icc (1098612288668109691395/10^21) (1098612288668109691396/10^21) := by
  have he := Real.sum_range_sub_log_div_le (by norm_num : |(1/2:ℝ)| < 1) 40
  norm_num [Finset.sum_range_succ] at he
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem scaled :
    36*(star.Q (5/3)-166/81)/(star.B (5/3)+2)^2 ∈
      Icc (104266821472253353292/10^19) (104266821472253353295/10^19) := by
  have hp : 0 < (star.B (5/3)+2)^2 :=
    pow_pos (by linarith only [dipole.1]) _
  constructor
  · apply (le_div_iff₀ hp).mpr
    have hu := pow_le_pow_left₀ (by linarith only [dipole.1] : 0 ≤ star.B (5/3)+2)
      (add_le_add_left dipole.2 2) 2
    linarith only [hu,projected.1]
  · apply (div_le_iff₀ hp).mpr
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 452690340132328303204/10^21+2)
      (add_le_add_left dipole.1 2) 2
    linarith only [hl,projected.2]

/-- The strict, eighteen-place enclosure in Appendix A. -/
theorem spin : endpoint.Qbar ∈
    Ioo (1021242052548009419/10^18) (1021242052548009420/10^18) := by
  have hd : 0 < 1215*(308-81*Real.log 3) := by linarith only [logarithm.2]
  have hv : endpoint.Qbar - 1 ∈
      Ioo (21242052548009419/10^18) (21242052548009420/10^18) := by
    change delta star vA hA ∈ _
    rw [scalar_identity,div_mul_eq_mul_div]
    constructor
    · apply (lt_div_iff₀ hd).mpr
      linarith only [scaled.1,logarithm.1]
    · apply (div_lt_iff₀ hd).mpr
      linarith only [scaled.2,logarithm.2]
  constructor <;> linarith only [hv.1,hv.2]

theorem inertia : endpoint.Ibar ∈
    Ioo (4045783599652185825/10^18) (4045783599652185826/10^18) := by
  have hp : 0 < star.B (5/3) := by linarith only [dipole.1]
  have hd : 0 < star.B (5/3)+3 := by positivity
  unfold endpoint
  rw [(RatioBridge.uniform_values star).2,Ratio.joinI_formula hp,mul_div_assoc']
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [dipole.1]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [dipole.2]

theorem electric : endpoint.Lambda ∈
    Ioo (65749700457031512/10^18) (65749700457031513/10^18) := by
  have hd : 0 < 5*(308-81*Real.log 3) := by linarith only [logarithm.2]
  unfold endpoint
  rw [(RatioBridge.uniform_values star).1]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [logarithm.1]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [logarithm.2]

theorem ratio : endpoint.Lambda/endpoint.Ibar^2 ∈
    Ioo (40168765003264/10^16) (40168765003265/10^16) := by
  have hi : 0 < endpoint.Ibar := by linarith only [inertia.1]
  have hi₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4045783599652185825/10^18) inertia.1.le 2
  have hi₁ := pow_le_pow_left₀ hi.le inertia.2.le 2
  constructor
  · apply (lt_div_iff₀ (pow_pos hi 2)).mpr
    linarith only [hi₁,electric.1]
  · apply (div_lt_iff₀ (pow_pos hi 2)).mpr
    linarith only [hi₀,electric.2]

end KerrGaps.Uniform.Digits
