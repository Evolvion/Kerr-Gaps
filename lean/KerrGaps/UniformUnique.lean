import KerrGaps.UniformReference

/-!
# Uniqueness on the physical uniform arc

Bounded solutions of the homogeneous difference equation have zero
residual at every precision. The singular endpoint comparison therefore
forces their difference to vanish.
-/

noncomputable section
namespace KerrGaps.Sharp.Tube

open Set Legendre

private theorem identically_zero (D D' : ℝ → ℝ)
    (bound : ∃ M : ℝ, ∀ A ∈ domain, |D A| ≤ M)
    (der : ∀ A ∈ domain, HasDerivWithinAt D (D' A) (Ici (5/3)) A)
    (eq : ∀ A ∈ domain, ∃ k : ℝ, 3 ≤ k ∧ Spin.coreFlow A * D' A + k * D A = 0)
    {A : ℝ} (ha : A ∈ domain) : D A = 0 := by
  by_contra h
  have he := abs_pos.mpr h
  have hh := singular_error D D' |D A| he bound der (by
    intro t ht
    obtain ⟨k,hk,h₀⟩ := eq t ht
    refine ⟨k,hk,?_⟩
    rw [h₀,abs_zero]
    exact mul_nonneg (by positivity) (coord_range ht).1.le) ha
  have hx := (coord_range ha).2
  unfold coord at hx
  linarith only [hh,he,mul_le_mul_of_nonneg_left hx he.le]

theorem same_dipole (c d : Reference) {A : ℝ} (ha : A ∈ domain) :
    c.B A = d.B A := by
  apply sub_eq_zero.mp
  apply identically_zero (fun t => c.B t-d.B t) (fun t => c.B' t-d.B' t) _ _ _ ha
  · refine ⟨1,fun t ht => ?_⟩
    obtain ⟨hl,hu⟩ := ref_b c ht
    obtain ⟨hl',hu'⟩ := ref_b d ht
    rw [abs_le]
    constructor <;> linarith
  · exact fun t ht => ((c.db t (interior ht)).fun_sub (d.db t (interior ht))).hasDerivWithinAt
  · intro t ht
    refine ⟨t+2+c.B t+d.B t,by linarith only [ht.1,(ref_b c ht).1,(ref_b d ht).1],?_⟩
    linear_combination c.eqB t (interior ht) - d.eqB t (interior ht)

theorem same_quadrupole (c d : Reference) (hc : Bounded c) (hd : Bounded d)
    {A : ℝ} (ha : A ∈ domain) : c.Q A = d.Q A := by
  apply sub_eq_zero.mp
  apply identically_zero (fun t => c.Q t-d.Q t) (fun t => c.Q' t-d.Q' t) _ _ _ ha
  · obtain ⟨M,hm⟩ := hc
    obtain ⟨N,hn⟩ := hd
    exact ⟨M+N,fun t ht => (abs_sub _ _).trans (add_le_add (hm t ht) (hn t ht))⟩
  · exact fun t ht => (c.dq t ht).fun_sub (d.dq t ht)
  · intro t ht
    refine ⟨6+2*c.B t,by linarith only [(ref_b c ht).1],?_⟩
    have hh := d.eqQ t ht
    rw [← same_dipole c d ht] at hh
    linear_combination c.eqQ t ht - hh

theorem same_surface (c : Reference) (hc : Bounded c) :
    referenceSurface c vA hA = referenceSurface Power.star vA hA := by
  have h : (5/3:ℝ) ∈ domain := by constructor <;> norm_num
  unfold referenceSurface
  rw [same_dipole c Power.star h,same_quadrupole c Power.star hc Power.bounded h]

end KerrGaps.Sharp.Tube
