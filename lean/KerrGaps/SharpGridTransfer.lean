import KerrGaps.SharpGridRows
import KerrGaps.SharpDerivative

/-!
# The full uniform comparison checks

The theorem uses only the reference equations and boundedness of Q on
the uniform branch. All endpoint constants and all 35 strict lower
bounds are consequences.
-/

noncomputable section
namespace KerrGaps.Sharp.Grid

open Enclosure Legendre

private theorem transfer {d : Slice} {y : ℝ} (hy : corner.Has y)
    (model : ∀ i, Covers y (coeff i) (assign d i))
    {t : Triple} {bound : E} {r : Row} {n : ℕ} {u l : ℝ}
    (checked : pass t bound n = true) (rep : Represents d t r u)
    (hu : 0 < u) (hb : bound.val (assign d) = 100*u*l) :
    r.Pass d.width l := by
  have pos : ∀ e ∈ tests t bound, 0 < e.val (assign d) :=
    fun e he => positive (Expr.sound model e) hy ((List.all_eq_true.mp checked) e he)
  simp only [tests, List.forall_mem_cons, List.not_mem_nil, false_implies] at pos
  obtain ⟨hz,hx,ht⟩ := rep
  simp only [Expr.plus, Expr.times, Expr.minus, hz, hx, ht, hb, width] at pos
  norm_num [OfNat.ofNat, Expr.val] at pos
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := pos
  unfold Row.Pass
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_left _ hu.le <;>
    linarith only [h₀,h₁,h₂,h₃,h₄]

theorem controls (c : Reference) (finite : Tube.Bounded c) {j : JoinData} (hj : JoinTight j)
    {y : ℝ} (hy : y ∈ Tube.domain) : (c.slice j y).Controls := by
  let d := c.slice j y
  have ht := Tube.point hy
  have model := sound c finite hj hy
  have ha : 0 < d.a := by
    change 0 < (y+1)/2
    linarith only [hy.1]
  have h₀ : (0 : E).val (assign d) = 0 := by norm_num [OfNat.ofNat, Expr.val]
  have hN : N.val (assign d) = d.N := by
    simp only [N, s, Expr.times, Expr.plus]
    norm_num [A, OfNat.ofNat, Expr.val, assign, Slice.N, Slice.s]
    ring
  change d.Controls
  constructor
  · apply transfer ht model check_G (grow d ha) (by positivity)
    simp only [Expr.times]
    norm_num [a, OfNat.ofNat, Expr.val, assign]
    ring
  · apply transfer ht model check_DG (mixed d ha) (by positivity)
    simp only [Expr.times]
    norm_num [a, OfNat.ofNat, Expr.val, assign]
    ring
  · apply transfer ht model check_J (jm d) (by norm_num)
    simp only [Expr.times]
    norm_num [OfNat.ofNat, Expr.val]
  · intro T hT
    rcases hT with rfl|rfl
    · have h₂ := nr d 0
      have h₁ := mr d 0
      rw [h₀] at h₂ h₁
      constructor
      · apply transfer ht model check_R_zero h₂ (by norm_num)
        simp only [Expr.times]
        norm_num [OfNat.ofNat, Expr.val]
      · apply transfer ht model check_margin_zero h₁ (by norm_num)
        simp only [Expr.times]
        norm_num [OfNat.ofNat, Expr.val]
    · have h₂ := nr d N
      have h₁ := mr d N
      rw [hN] at h₂ h₁
      constructor
      · apply transfer ht model check_R_top h₂ (by norm_num)
        simp only [Expr.times]
        norm_num [OfNat.ofNat, Expr.val]
      · apply transfer ht model check_margin_top h₁ (by norm_num)
        simp only [Expr.times]
        norm_num [OfNat.ofNat, Expr.val]

theorem checks (c : Reference) (finite : Tube.Bounded c) :
    Checks c (joinData c vA hA (delta c vA hA)) :=
  fun _ hy => controls c finite (Tube.join_controls c finite) hy

end KerrGaps.Sharp.Grid
