import KerrGaps.RigidityBridgeMargin
import KerrGaps.SpinBounds

/-!
# Quantitative sharp spin comparison, including the moving join

Time zero is the last normalization crossing. It can already be in
vacuum, so strict pressure is needed only on an early interval. The
two gap formulas may alternate any number of times along the history.
The scalar enclosure and Bernstein controls are obtained internally
from the equations of the bounded uniform reference.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

abbrev level (c : Reference) : ℝ := delta c vA hA
abbrev join (c : Reference) : JoinData := joinData c vA hA (level c)
abbrev left (c : Reference) (p : Region.Path) (q : ℝ → ℝ) :=
  outerGap p q vA hA (level c)
abbrev right (c : Reference) (p : Region.Path) (q : ℝ → ℝ) :=
  innerGap c (join c) p q

def raw (c : Reference) (p : Region.Path) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if p.A x ≤ 5/3 then left c p q x else right c p q x

def strength (m : ℝ) : ℝ := min (m/864) (17/300)

/-- Conditions on one normalized stellar history. The lower bound on
p.matter = E + P asserts nonnegative E, since the right side is P. -/
structure History (c : Reference) (p : Region.Path) (q : ℝ → ℝ) : Prop where
  flow : Region.Flow p 0
  cont : ContinuousOn q (Iic 0)
  projected : Projected p q 0
  center : Tendsto q atBot (𝓝 (2/3))
  core : ∀ᶠ x in atBot, p.t x < V (p.A x)
  vacuum : ∀ x ≤ 0, p.t x ≤ V (p.A x)
  cap : ∀ x ≤ 0, p.t x ≤ s p x / 2
  energy : ∀ x < 0, ((p.A x)^2 - 1 - (p.t x)^2)/2 ≤ p.matter x
  bounded : Tube.Bounded c

variable {c : Reference} {p : Region.Path} {q : ℝ → ℝ} {x m : ℝ}

theorem match_gap (hx : p.A x = 5/3) : left c p q x = right c p q x :=
  join_gap (reference_matches c SpinBounds.Motion.join_basis.1
    SpinBounds.Motion.join_basis.2) q hx

theorem raw_left (hx : p.A x ≤ 5/3) : raw c p q x = left c p q x := ite_eq_left hx

theorem raw_right (hx : 5/3 ≤ p.A x) : raw c p q x = right c p q x := by
  rcases hx.eq_or_lt with he | hl
  · exact (raw_left he.symm.le).trans (match_gap he.symm)
  · exact ite_eq_right hl.not_ge

namespace History

variable (f : History c p q)
include f

theorem range : 0 ≤ level c ∧ level c ≤ 21243/1000000 := by
  obtain ⟨hl,hu⟩ := Tube.join_delta c f.bounded
  unfold level
  constructor <;> linarith only [hl,hu]

theorem checks : Checks c (join c) := Grid.checks c f.bounded

theorem outer : OuterSource p q vA hA (level c) 0 := by
  intro y hy ha
  obtain ⟨m,hm,hc⟩ := margin
  have h := outer_margin hm hc f.flow hy ha (f.vacuum y hy.le) f.range
  have hp : 0 < m/864 := by positivity
  exact ⟨_,(mul_nonneg hp.le (sub_nonneg.mpr (f.vacuum y hy.le))).trans h,
    fun hlt => (mul_pos hp (sub_pos.mpr hlt)).trans_le h,
    bare_derivative f.flow f.projected hy (f.vacuum y hy.le)
      (Legendre.laws (f.flow.low y hy.le)) (level c)⟩

theorem left_cont : ContinuousOn (left c p q) (Iic 0 ∩ p.A ⁻¹' Iic (5/3)) :=
  outer_cont f.flow f.cont (Legendre.vA_continuous.mono Ioc_subset_Ioi_self)
    (Legendre.hA_continuous.mono Ioc_subset_Ioi_self) _

theorem right_cont : ContinuousOn (right c p q) (Iic 0 ∩ p.A ⁻¹' Ici (5/3)) :=
  inner_cont f.flow _ _ f.cont

/-- The composite comparison is strictly positive even before the
crossing. This is the sharp comparison applied to each incoming cut. -/
theorem positive (hx : x ≤ 0) : 0 < raw c p q x := by
  obtain ⟨r,hr⟩ := eventually_atBot.mp ((eventually_le_atBot 0).and f.core)
  have hz := center_outer (restrict f.flow (hr r le_rfl).1) f.center
    (fun y hy => (hr y hy.le).2) (level c)
  have hsub : Iic x ⊆ Iic 0 := Iic_subset_Iic.mpr hx
  obtain ⟨a,ha,hl,hp⟩ := outer_seed (restrict f.flow hx)
    (f.left_cont.mono (inter_subset_inter hsub (Subset.refl _))) hz f.core
    (fun y hy => f.outer y (hy.trans_le hx))
  have sub : Icc a x ⊆ Iic 0 := Icc_subset_Iic_self.trans hsub
  refine Join.joined ha (f.flow.ca.mono sub) ((cont_damping f.flow).mono sub)
    (f.left_cont.mono (inter_subset_inter sub (Subset.refl _)))
    (f.right_cont.mono (inter_subset_inter sub (Subset.refl _)))
    (fun _ _ he => match_gap he) (fun y hy => f.outer.rate y (hy.2.trans_le hx)) ?_ ?_
  · intro y hy hu
    obtain ⟨d,h₁,h₂⟩ := inner_rate f.flow c (join c) f.projected f.cap f.checks y
      (hy.2.trans_le hx) hu
    exact ⟨d,h₁.le,h₂⟩
  · rw [ite_eq_left hl]
    exact hp

/-- W < 4+6(A−1)/5, Y < 10 and A>1 give a constant lower damping
bound independent of the crossing and of the central pressure. -/
theorem lower_damping (hx : x ≤ 0) : -16 ≤ damping p x := by
  have fx := restrict f.flow hx
  have hh := f.cap x hx
  unfold s at hh
  have hY : p.T x / p.t x ^ 2 < 10 := fx.Y_bound.2
  unfold damping Region.damping
  apply (le_div_iff₀ (f.flow.posA x hx)).mpr
  linarith only [hh,hY,fx.W_basic,f.flow.low x hx]

theorem capped (hx : x ≤ 0) : p.t x ≤ control (p.A x) :=
  le_min (f.vacuum x hx) (f.cap x hx)

/-- Both branch derivatives have the same quantitative lower estimate.
The point x need not have an interval of its own branch to its right. -/
theorem left_rate (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    (hx : x < 0) (ha : p.A x ≤ 5/3) :
    ∃ d, HasDerivWithinAt (left c p q) d (Ici x ∩ p.A ⁻¹' Iic (5/3)) x ∧
      strength m * (control (p.A x) - p.t x) ≤ d + 16 * left c p q x := by
  have der := bare_derivative f.flow f.projected hx (f.vacuum x hx.le)
    (Legendre.laws (f.flow.low x hx.le)) (level c)
  refine ⟨_,der.mono inter_subset_left,?_⟩
  have hp : 0 < left c p q x := raw_left ha ▸ f.positive hx.le
  have h₁ := mul_le_mul_of_nonneg_right (f.lower_damping hx.le) hp.le
  have h₂ : strength m * (control (p.A x) - p.t x) ≤
      m/864 * (V (p.A x) - p.t x) :=
    mul_le_mul (min_le_left _ _) (sub_le_sub (min_le_left _ _) le_rfl)
      (sub_nonneg.mpr (f.capped hx.le)) (by positivity)
  have h₃ := h₂.trans (outer_margin hm hc f.flow hx ha (f.vacuum x hx.le) f.range)
  unfold left at *
  linarith only [h₁,h₃]

theorem right_rate (m : ℝ) (hx : x < 0) (ha : 5/3 ≤ p.A x) :
    ∃ d, HasDerivWithinAt (right c p q) d (Ici x ∩ p.A ⁻¹' Ici (5/3)) x ∧
      strength m * (control (p.A x) - p.t x) ≤ d + 16 * right c p q x := by
  refine ⟨_,inner_derivative f.flow c (join c) f.projected x hx ha,?_⟩
  have hp : 0 < right c p q x := raw_right ha ▸ f.positive hx.le
  have h₁ := mul_le_mul_of_nonneg_right (f.lower_damping hx.le) hp.le
  have h₂ := (inner_residual f.flow c (join c) f.cap f.checks x hx.le ha).1
  have h₃ := mul_le_mul_of_nonneg_right
    (show strength m ≤ 17/300 from min_le_right _ _) (sub_nonneg.mpr (f.capped hx.le))
  have h₄ : (17/300) * (s p x/2 - p.t x) ≤
      (c.slice (join c) (p.A x)).residual (p.t x) (Z c p x) (p.T x) / p.A x := by
    apply (le_div_iff₀ (f.flow.posA x hx.le)).mpr
    have hh := mul_le_mul_of_nonneg_left (f.flow.high x hx.le).le
      (sub_nonneg.mpr (f.cap x hx.le))
    linarith only [hh,h₂]
  rw [control_core ha] at h₃ ⊢
  change strength m * (s p x/2 - p.t x) ≤ 17/300 * (s p x/2 - p.t x) at h₃
  unfold right s at *
  linarith only [h₁,h₃,h₄]

/-- Recover ḣ ≤ 1/2 from nonnegative energy and the projected equations. -/
theorem metric_slope (hx : x < 0) :
    ∃ d, HasDerivWithinAt (fun z => p.A z - p.t z) d (Ici x) x ∧ d ≤ 1/2 := by
  refine ⟨_,(f.flow.da x hx).fun_sub (f.flow.dt x hx),?_⟩
  rw [← sub_div]
  apply (div_le_iff₀ (f.flow.posA x hx.le)).mpr
  have he := f.energy x hx
  unfold Region.Path.matter at he
  linarith only [he,sq_nonneg (p.A x - p.t x),f.flow.low x hx.le]

end History
end KerrGaps.Rigidity.Bridge
