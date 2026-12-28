import KerrGaps.SharpResidual
import KerrGaps.SharpJoinBounds

/-!
# Uniform reference estimates

The derivative is estimated through the equation. No bound on a derivative
is inferred by differentiating an inequality.
-/

noncomputable section
namespace KerrGaps.Sharp.Tube

open Set Enclosure Legendre

private theorem rate_bound {A u v k e : ℝ} (h : A ∈ domain) (he : 0 ≤ e)
    (hk : k ∈ Icc (0 : ℝ) 8) (hu : |u| ≤ e*coord A)
    (hv : |Spin.coreFlow A*v+k*u| ≤ 2*e*coord A) : |v| ≤ 3*e := by
  have ht := (coord_range h).1
  have hk' : |k| ≤ 8 := by rw [abs_of_nonneg hk.1]; exact hk.2
  have h₁ := mul_le_mul hk' hu (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁
  have h₂ := abs_sub (Spin.coreFlow A*v+k*u) (k*u)
  rw [add_sub_cancel_right, abs_mul] at h₂
  have h₃ : 4*coord A ≤ |Spin.coreFlow A| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [coord, Spin.coreFlow]
    linarith only [mul_nonneg (show 0 ≤ A-1 by linarith only [h.1])
      (show 0 ≤ 3-A by linarith only [h.2])]
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (abs_nonneg v), hv, mul_nonneg he ht.le]

variable (c : Reference) {A : ℝ}

theorem b_rate (h : A ∈ domain) : |bRate c A| ≤ 3/10^22 := by
  have hk : A+2+c.B A+Bhat c A ∈ Icc (0:ℝ) 8 := by
    obtain ⟨hl,hu⟩ := ref_b c h
    obtain ⟨pl,pu⟩ := b_limits c h
    constructor <;> linarith only [h.1,h.2,hl,hu,pl,pu]
  exact (rate_bound h (by norm_num) hk (b_error c h) (b_res c h)).trans (by norm_num)

theorem q_rate (finite : Bounded c) (h : A ∈ domain) : |qRate c A| ≤ 3/10^20 := by
  have hk : 6+2*c.B A ∈ Icc (0:ℝ) 8 := by
    obtain ⟨hl,hu⟩ := ref_b c h
    constructor <;> linarith
  exact (rate_bound h (by norm_num) hk (q_error c finite h) (q_res c h)).trans (by norm_num)

theorem join_coord : atJoin.Has (coord (5/3)) := by
  norm_num [atJoin, coord, Band.Has, scale]

theorem join_b :
    c.B (5/3) ∈ Icc (45269033/100000000) (45269035/100000000) := by
  have hp := bound c zero_offset join_coord b_join
  change _ ≤ Bhat c (5/3) ∧ Bhat c (5/3) ≤ _ at hp
  norm_num [scale] at hp
  have he := abs_le.mp (b_error c (by constructor <;> norm_num : (5/3 : ℝ) ∈ domain))
  rw [bError, coord] at he
  constructor <;> linarith only [hp.1,hp.2,he.1,he.2]

theorem join_q (finite : Bounded c) :
    c.Q (5/3) ∈ Icc (37917072/10000000) (37917075/10000000) := by
  have hp := bound c zero_offset join_coord q_join
  change _ ≤ Qhat c (5/3) ∧ Qhat c (5/3) ≤ _ at hp
  norm_num [scale] at hp
  have he := abs_le.mp (q_error c finite (by constructor <;> norm_num : (5/3 : ℝ) ∈ domain))
  rw [qError, coord] at he
  constructor <;> linarith only [hp.1,hp.2,he.1,he.2]

theorem join_delta (finite : Bounded c) :
    delta c vA hA ∈ Icc (21242044/1000000000) (21242062/1000000000) :=
  delta_tight c (join_b c) (join_q c finite)

theorem join_controls (finite : Bounded c) :
    JoinTight (joinData c vA hA (delta c vA hA)) :=
  join_tight c (join_b c) (join_q c finite)

end KerrGaps.Sharp.Tube
