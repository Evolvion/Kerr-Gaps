import KerrGaps.SharpScalar

/-!
# Scalar intervals for the uniform join

The log estimate uses the odd power series at one half with a rigorous
remainder. All five controls are then enclosed by rational operations
on the two uniform endpoint values and this logarithm.
-/

noncomputable section
namespace KerrGaps.Sharp

open Legendre

structure JoinTight (j : JoinData) : Prop where
  L : j.L ∈ Set.Icc (142074/100000) (142075/100000)
  m : j.m ∈ Set.Icc (28962/100000) (28964/100000)
  k : j.k ∈ Set.Icc (49410/100000) (49411/100000)
  p : j.p ∈ Set.Icc (21037/100000) (21038/100000)
  g : j.g ∈ Set.Icc (42886/1000000) (42887/1000000)

theorem log_three_tight :
    Real.log 3 ∈ Set.Icc (109861228/100000000) (109861230/100000000) := by
  have he := Real.sum_range_sub_log_div_le (by norm_num : |(1/2:ℝ)| < 1) 15
  norm_num [Finset.sum_range_succ] at he
  constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]

private theorem product_range {x y a b c d : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    x*y ∈ Set.Icc (a*c) (b*d) :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩

private theorem join_square {b : ℝ}
    (hb : b ∈ Set.Icc (45269033/100000000) (45269035/100000000)) :
    (b+2)^2 ∈ Set.Icc ((45269033/100000000+2)^2) ((45269035/100000000+2)^2) :=
  ⟨pow_le_pow_left₀ (by norm_num) (add_le_add_left hb.1 2) 2,
    pow_le_pow_left₀ (by linarith only [hb.1]) (add_le_add_left hb.2 2) 2⟩

/-- Scalar excess with eight significant decimal places of input data. -/
theorem delta_tight (c : Reference)
    (hb : c.B (5/3) ∈ Set.Icc (45269033/100000000) (45269035/100000000))
    (hq : c.Q (5/3) ∈ Set.Icc (37917072/10000000) (37917075/10000000)) :
    delta c vA hA ∈ Set.Icc (21242044/1000000000) (21242062/1000000000) := by
  have hs := join_square hb
  have hp : 0 < (c.B (5/3)+2)^2 := by linarith only [hs.1]
  have hx : 36*(c.Q (5/3)-166/81)/(c.B (5/3)+2)^2 ∈
      Set.Icc (36*(28963003/100000000)) (36*(28963009/100000000)) := by
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith only [hs.2, hq.1]
    · apply (div_le_iff₀ hp).mpr
      linarith only [hs.1, hq.2]
  have hl := log_three_tight
  have hd : 0 < 1215*(308-81*Real.log 3) := by linarith only [hl.2]
  rw [scalar_identity, div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [hx.1, hl.1]
  · apply (div_le_iff₀ hd).mpr
    linarith only [hx.2, hl.2]

private theorem hA_join : hA (5/3) = 225/256 + 2187/1024*Real.log 3 := by
  have ha : (1:ℝ) < 5/3 := by norm_num
  have hv : V (5/3) = 4/3 := by nlinarith only [V_pos ha, V_square ha]
  have hl : Real.log 9 = 2*Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  rw [hA_eq ha, hv]
  norm_num [He, Q₂, logRatio, hl]
  ring

/-- In m the two basis functions occur only in the same combination
as in the exterior scalar normalization. -/
theorem join_scalar_forms (c : Reference) (d : ℝ) :
    let j := joinData c vA hA d
    let u := c.B (5/3) + 2
    j.m = 23/108 + 135/8192*(d*(308-81*Real.log 3)) ∧
    j.g = 13/384 + 135/1024*(d*hA (5/3)) ∧
    j.L = 2*(j.m*u) ∧ j.k = 17/72 + j.g*u^2 ∧ j.p = 2*(j.g*u) := by
  have ha : (1:ℝ) < 5/3 := by norm_num
  have hv : V (5/3) = 4/3 := by nlinarith only [V_pos ha, V_square ha]
  have hh : H (5/3) = 1/3 := by rw [H, hv]; norm_num
  dsimp only [joinData, g₀, g₁, F₁]
  rw [hh, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (5*d/288) * scalar_basis
  all_goals ring

theorem join_tight (c : Reference)
    (hb : c.B (5/3) ∈ Set.Icc (45269033/100000000) (45269035/100000000))
    (hq : c.Q (5/3) ∈ Set.Icc (37917072/10000000) (37917075/10000000)) :
    JoinTight (joinData c vA hA (delta c vA hA)) := by
  let j := joinData c vA hA (delta c vA hA)
  have he := delta_tight c hb hq
  have hl := log_three_tight
  have hd : 308-81*Real.log 3 ∈ Set.Icc
      (308-81*(109861230/100000000)) (308-81*(109861228/100000000)) := by
    constructor <;> linarith only [hl.1, hl.2]
  have hh : hA (5/3) ∈ Set.Icc (32252588/10000000) (32252589/10000000) := by
    rw [hA_join]
    constructor <;> linarith only [hl.1, hl.2]
  have hu : c.B (5/3)+2 ∈ Set.Icc (45269033/100000000+2) (45269035/100000000+2) :=
    ⟨add_le_add_left hb.1 2, add_le_add_left hb.2 2⟩
  obtain ⟨hm, hg, hL, hk, hp⟩ := join_scalar_forms c (delta c vA hA)
  have hm' : j.m ∈ Set.Icc (2896300/10000000) (2896301/10000000) := by
    have h := product_range he hd (by norm_num) (by norm_num)
    constructor <;> linarith only [hm, h.1, h.2]
  have hg' : j.g ∈ Set.Icc (4288639/100000000) (4288640/100000000) := by
    have h := product_range he hh (by norm_num) (by norm_num)
    constructor <;> linarith only [hg, h.1, h.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := product_range hm' hu (by norm_num) (by norm_num)
    constructor <;> linarith only [hL, h.1, h.2]
  · constructor <;> linarith only [hm'.1, hm'.2]
  · have h := product_range hg' (join_square hb) (by norm_num) (by norm_num)
    constructor <;> linarith only [hk, h.1, h.2]
  · have h := product_range hg' hu (by norm_num) (by norm_num)
    constructor <;> linarith only [hp, h.1, h.2]
  · constructor <;> linarith only [hg'.1, hg'.2]

end KerrGaps.Sharp
end
