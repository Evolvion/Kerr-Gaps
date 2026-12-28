import KerrGaps.UniformUnique
import KerrGaps.SpinBounds

/-!
# Sharp class B comparisons with an explicit reference

No numerical data for the comparison sphere are supplied. Its exact
definition uses convergent series, and its displayed rational intervals
are obtained independently from the polynomial residual estimates.
-/

noncomputable section
namespace KerrGaps.Uniform

open Set Matching Sharp Legendre

def endpoint : Surface := referenceSurface Power.star vA hA

theorem inertia : endpoint.Ibar ∈ Icc (404578359/10^8) (404578361/10^8) := by
  obtain ⟨hl,hu⟩ := Tube.join_b Power.star
  have hp : 0 < Power.star.B (5/3) := by linarith
  unfold endpoint
  rw [(RatioBridge.uniform_values Power.star).2, Ratio.joinI_formula hp]
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem electric : endpoint.Lambda ∈ Icc (657497002/10^10) (657497008/10^10) := by
  obtain ⟨hl,hu⟩ := log_three_tight
  have hp : 0 < 5*(308-81*Real.log 3) := by linarith
  unfold endpoint
  rw [(RatioBridge.uniform_values Power.star).1]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [hl]
  · apply (div_le_iff₀ hp).mpr
    linarith only [hu]

theorem ratio :
    endpoint.Lambda/endpoint.Ibar^2 ∈ Icc (40168764/10^10) (40168766/10^10) := by
  have hi : 0 < endpoint.Ibar := by linarith only [inertia.1]
  have hi₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 404578359/10^8) inertia.1 2
  have hi₁ := pow_le_pow_left₀ hi.le inertia.2 2
  constructor
  · apply (le_div_iff₀ (pow_pos hi 2)).mpr
    linarith only [hi₁,electric.1]
  · apply (div_le_iff₀ (pow_pos hi 2)).mpr
    linarith only [hi₀,electric.2]

theorem spin : endpoint.Qbar ∈ Icc (1021242044/10^9) (1021242062/10^9) := by
  obtain ⟨hl,hu⟩ := Tube.join_delta Power.star Power.bounded
  unfold delta at hl hu
  unfold endpoint
  constructor <;> linarith only [hl,hu]

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} {u : Surface}

theorem comparison (m : SpinBounds.Motion p q r) (tr : Trace p q vA hA r u)
    (mean : RatioBridge.Mean p r) :
    endpoint.Lambda/endpoint.Ibar^2 < u.Lambda/u.Ibar^2 ∧ endpoint.Qbar < u.Qbar :=
  m.uniform_of_mean tr Power.star mean Power.bounded

theorem lower (m : SpinBounds.Motion p q r) (tr : Trace p q vA hA r u)
    (mean : RatioBridge.Mean p r) :
    40168764/10^10 < u.Lambda/u.Ibar^2 ∧ 1021242044/10^9 < u.Qbar := by
  obtain ⟨h₁,h₂⟩ := comparison m tr mean
  exact ⟨ratio.1.trans_lt h₁,spin.1.trans_lt h₂⟩

end KerrGaps.Uniform
