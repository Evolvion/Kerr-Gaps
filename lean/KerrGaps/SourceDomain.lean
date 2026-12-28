import KerrGaps.SourceReal
import Mathlib.Tactic.LinearCombination
import KerrGaps.SourceChecks

/-!
# Coverage of the physical boxes

Use t/(1+t) in each of the three coordinates. The constant-level tests
extend ρ to 10001/10000, so the vacuum face ρ = 1 is covered by a
finite parameter. For the two closed β cuts we likewise use slightly
larger endpoints 501/1000 and 681/1000. The variable-level sign is
strict on the open matter side ρ < 1 only.
-/

namespace KerrGaps.Source
open Orthant Poly

theorem slot {l r v : ℝ} (hl : l ≤ v) (hr : v < r) :
    ∃ x : ℝ, 0 ≤ x ∧ l+r*x = (1+x)*v := by
  have hp := sub_pos.mpr hr
  refine ⟨(v-l)/(r-v), div_nonneg (sub_nonneg.mpr hl) hp.le, ?_⟩
  field_simp
  ring

structure Chart (B : Sector) (β ρ X : ℝ) : Prop where
  base : 0 < (B.base : ℝ)
  scale : 0 < (B.scale : ℝ)
  denom : 0 < (B.denom : ℝ)
  left : 0 ≤ β
  right : (B.base : ℝ)*β < B.top
  rho : β ≤ ρ ∧ ρ ≤ 1
  bottom : 0 ≤ X
  top : B.scale*X < B.scale*4 - B.slope*β

variable {β ρ X : ℝ} {B : Sector} {i : End}

/-- A single strict integer check applies throughout the indicated box. -/
theorem Chart.corner (b : Chart B β ρ X) {L H : ℤ}
    (pass : Coeff.pos (trial B i L H).expand = true) :
    0 < fixed B.kind i β ρ X (L/(B.denom : ℝ)) (H/(B.denom : ℝ)) := by
  obtain ⟨x, hx, hβ⟩ := slot (mul_nonneg b.base.le b.left) b.right
  obtain ⟨y, hy, hρ⟩ := slot (l := 10000*β) (v := 10000*ρ) (r := 10001)
    (by linarith only [b.rho.1]) (by linarith only [b.rho.2])
  obtain ⟨z, hz, hX⟩ := slot (mul_nonneg b.scale.le b.bottom) b.top
  let φ := Expr.atPoint x y z
  let n := Expr.lit B.top * Expr.s
  let d := Expr.lit B.base * (1+Expr.s)
  have hn : φ n = φ d*β := by
    simp only [φ, n, d, Scale.times, Scale.plus, Scale.lit]
    norm_num [Expr.atPoint, OfNat.ofNat]
    linarith only [hβ]
  have hd : 0 < φ d := by
    simp only [φ, d, Scale.times, Scale.plus, Scale.lit]
    norm_num [Expr.atPoint, OfNat.ofNat]
    exact mul_pos b.base (by positivity)
  have hs : 0 < (B.scale : ℝ) := b.scale
  have he : 0 < (B.denom : ℝ) := b.denom
  have good := Expr.certificate hx hy hz pass
  unfold trial at good
  refine Scale.fixed_pos (e := .lit B.denom) B.kind i hn b.left ?_ ?_ ?_ ?_ hd ?_ ?_ he good
  · simp only [Scale.plus, Scale.times]
    norm_num [OfNat.ofNat, Expr.atPoint]
    linear_combination ((B.base : ℝ)*(1+x)) * hρ + 10000 * hβ
  · simp only [Scale.plus, Scale.times, Scale.minus, Scale.lit]
    norm_num [OfNat.ofNat, Expr.atPoint]
    linear_combination ((B.base : ℝ)*(1+x)) * hX - B.slope*z * hβ
  · rw [Scale.lit, Scale.lit, mul_div_cancel₀ _ he.ne']
  · rw [Scale.lit, Scale.lit, mul_div_cancel₀ _ he.ne']
  · simp only [Scale.times, Scale.plus]
    norm_num [OfNat.ofNat, Expr.atPoint]
    exact mul_pos (mul_pos (by norm_num) (mul_pos b.base (by positivity))) (by positivity)
  · simp only [Scale.times, Scale.plus, Scale.lit]
    norm_num [OfNat.ofNat, Expr.atPoint]
    exact mul_pos (mul_pos hs (mul_pos b.base (by positivity))) (by positivity)


structure High (β ρ X : ℝ) : Prop where
  left : 17/25 ≤ β
  right : β < 707107/1000000
  rho : β ≤ ρ ∧ ρ < 1
  bottom : 3/2 ≤ X
  top : X < 4 - (4-5931/5000)*β

def cut (β : ℝ) (j : ℤ) := 4*β+(1-β)*j

theorem High.corner (b : High β ρ X) {L H j : ℤ}
    (l : cut β j ≤ 4*ρ) (r : 4*ρ < cut β (j+1))
    (pass : Coeff.pos (highTrial j i L H).expand = true) :
    0 < inner i β ρ X (L/(1000:ℝ)) (H/(1000:ℝ)) := by
  obtain ⟨x, hx, hβ⟩ := slot (l := 680000) (v := 1000000*β) (r := 707107)
    (by linarith only [b.left]) (by linarith only [b.right])
  obtain ⟨y, hy, hρ⟩ := slot l r
  simp only [cut, Int.cast_add, Int.cast_one] at hρ
  obtain ⟨z, hz, hX⟩ := slot (l := 7500) (v := 5000*X) (r := 20000-14069*β)
    (by linarith only [b.bottom]) (by linarith only [b.top])
  let φ := Expr.atPoint x y z
  let n := 680000+707107*Expr.s
  let d := 1000000*(1+Expr.s)
  have hn : φ n = φ d*β := by
    simp only [φ, n, d, Scale.times, Scale.plus]
    norm_num [Expr.atPoint, OfNat.ofNat]
    linarith only [hβ]
  have hd : 0 < φ d := by
    simp only [φ, d, Scale.times, Scale.plus]
    norm_num [Expr.atPoint, OfNat.ofNat]
    positivity
  have good := Expr.certificate hx hy hz pass
  unfold highTrial at good
  refine Scale.lifted_pos i hn (by linarith only [b.left]) ?_ ?_ ?_ ?_ hd ?_ ?_ good
  · simp only [Scale.plus, Scale.times, Scale.minus, Scale.lit]
    norm_num [OfNat.ofNat, Expr.atPoint]
    linear_combination 1000000*(1+x) * hρ + (4-j+(4-(j+1:ℝ))*y) * hβ
  · simp only [Scale.plus, Scale.times, Scale.minus]
    norm_num [OfNat.ofNat, Expr.atPoint]
    linear_combination 1000000*(1+x)*hX - 14069*z*hβ
  · rw [Scale.lit]
    ring
  · rw [Scale.lit]
    ring
  · simp only [Scale.times, Scale.plus]
    norm_num [OfNat.ofNat, Expr.atPoint]
    positivity
  · simp only [Scale.times, Scale.plus]
    norm_num [OfNat.ofNat, Expr.atPoint]
    positivity

/-- There are no gaps or duplicate open ends at a subdivision. -/
theorem High.segment (b : High β ρ X) (i : End)
    (h₀ : Pass (highTrial 0 i) 5725 3723) (h₁ : Pass (highTrial 1 i) 5725 3723)
    (h₂ : Pass (highTrial 2 i) 5725 3723) (h₃ : Pass (highTrial 3 i) 5725 3723) :
    ∃ j, cut β j ≤ 4*ρ ∧ 4*ρ < cut β (j+1) ∧ Pass (highTrial j i) 5725 3723 := by
  rcases lt_or_ge (4*ρ) (cut β 1) with a | a
  · exact ⟨0, by simpa [cut] using mul_le_mul_of_nonneg_left b.rho.1 (by norm_num : (0:ℝ) ≤ 4),
      a, h₀⟩
  rcases lt_or_ge (4*ρ) (cut β 2) with c | c
  · exact ⟨1, a, c, h₁⟩
  rcases lt_or_ge (4*ρ) (cut β 3) with e | e
  · exact ⟨2, c, e, h₂⟩
  refine ⟨3, e, ?_, h₃⟩
  norm_num [cut]
  linarith only [b.rho.2]

end KerrGaps.Source
