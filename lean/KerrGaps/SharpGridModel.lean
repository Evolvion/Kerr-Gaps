import KerrGaps.SharpEstimates
import KerrGaps.SharpGrid

/-!
# The polynomial enclosures cover the reference and the matching data
-/

noncomputable section
namespace KerrGaps.Sharp.Grid

open Enclosure

def assign (d : Slice) : Key → ℝ
  | .A => d.A
  | .a => d.a
  | .B => d.B
  | .Q => d.Q
  | .dB => d.B'
  | .dQ => d.Q'
  | .L => d.L
  | .m => d.m
  | .k => d.k
  | .p => d.p
  | .g => d.g

theorem perturb {cs : List Band} {x u v : ℝ} (h : Covers x cs u)
    {r : ℤ} (he : |v-u| ≤ r/(scale : ℝ)) : Covers x (noisy cs r) v := by
  have hh : (Band.mk (-r) r).Has (v-u) := by
    obtain ⟨hl,hu⟩ := abs_le.mp he
    rw [← neg_div, div_le_iff₀ scale_real] at hl
    rw [le_div_iff₀ scale_real] at hu
    simp only [Band.Has, Int.cast_neg, mul_comm (scale : ℝ)]
    exact ⟨hl,hu⟩
  have hs := h.sum (Covers.single hh)
  rw [add_comm, sub_add_cancel] at hs
  exact hs

theorem half_rate {cs : List Band} {x v : ℝ} (h : Covers x cs v) :
    Covers x (Orthant.mul [Band.mk (-250000000000000000000000000000) (-250000000000000000000000000000)] cs) (-v/4) := by
  have hi : (Band.mk (-250000000000000000000000000000) (-250000000000000000000000000000)).Has (-1/4) := by
    norm_num [Band.Has, scale]
  convert (Covers.single hi).prod h using 1
  ring

theorem sound (c : Reference) (finite : Tube.Bounded c) {j : JoinData} (hj : JoinTight j)
    {y : ℝ} (hy : y ∈ Tube.domain) :
    ∀ i, Covers (Tube.coord y) (coeff i) (assign (c.slice j y) i) := by
  have e := Tube.models c y Tube.zero_offset
  have h₁ := (Tube.coord_range hy).2
  intro i
  cases i with
  | A =>
    refine ⟨(3:ℤ),(-4:ℤ),Band.integer _,Covers.single (Band.integer _),?_⟩
    norm_num [assign, Reference.slice, Tube.coord]
  | a =>
    refine ⟨(2:ℤ),(-2:ℤ),Band.integer _,Covers.single (Band.integer _),?_⟩
    norm_num [assign, Reference.slice, Slice.a, Slice.s, Tube.coord]
    ring
  | B =>
    refine perturb (Expr.sound e Tube.B) ?_
    change |Tube.bError c y| ≤ _
    exact (Tube.b_error c hy).trans (by norm_num [scale]; linarith)
  | Q =>
    refine perturb (Expr.sound e Tube.Q) ?_
    change |Tube.qError c y| ≤ _
    exact (Tube.q_error c finite hy).trans (by norm_num [scale]; linarith)
  | dB =>
    refine perturb (half_rate (e .bx)) ?_
    exact (Tube.b_rate c hy).trans (by norm_num [scale])
  | dQ =>
    refine perturb (half_rate (e .qx)) ?_
    exact (Tube.q_rate c finite hy).trans (by norm_num [scale])
  | L =>
    refine ⟨j.L+5/2,-15/2,?_,Covers.single ?_,?_⟩
    · norm_num [Band.Has, scale]
      constructor <;> linarith only [hj.L.1,hj.L.2]
    · norm_num [Band.Has, scale]
    · dsimp [assign, Reference.slice, Tube.coord]
      ring
  | k =>
    refine ⟨j.k+1/5,-3/5,?_,Covers.single ?_,?_⟩
    · norm_num [Band.Has, scale]
      constructor <;> linarith only [hj.k.1,hj.k.2]
    · norm_num [Band.Has, scale]
    · dsimp [assign, Reference.slice, Tube.coord]
      ring
  | m =>
    apply Covers.single
    norm_num [assign, Reference.slice, Band.Has, scale]
    constructor <;> linarith only [hj.m.1,hj.m.2]
  | p =>
    apply Covers.single
    norm_num [assign, Reference.slice, Band.Has, scale]
    constructor <;> linarith only [hj.p.1,hj.p.2]
  | g =>
    apply Covers.single
    norm_num [assign, Reference.slice, Band.Has, scale]
    constructor <;> linarith only [hj.g.1,hj.g.2]

end KerrGaps.Sharp.Grid
