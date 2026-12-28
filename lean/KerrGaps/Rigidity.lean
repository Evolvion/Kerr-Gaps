import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative estimates on the exterior tail (Section VI)

The time interval starts at the last crossing used for normalization and
ends anywhere in the vacuum exterior. Its length is allowed to vary.
Right derivatives permit finite jumps of the density.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

section Estimates

variable {a b c r : ℝ} {f g : ℝ → ℝ}

/-- Compare increments from a pointwise ordering of right derivatives. -/
theorem increment_le (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ d e, HasDerivWithinAt f d (Ici x) x ∧
      HasDerivWithinAt g e (Ici x) x ∧ d ≤ e) :
    f b - f a ≤ g b - g a := by
  let F := fun x => f x - g x
  have h (x : ℝ) (hx : x ∈ Ico a b) :
      ∃ d, HasDerivWithinAt F d (Ici x) x ∧ d ≤ 0 := by
    obtain ⟨d,e,df,dg,hle⟩ := hd x hx
    exact ⟨d-e, df.fun_sub dg, sub_nonpos.mpr hle⟩
  let d := fun x => if hx : x ∈ Ico a b then (h x hx).choose else 0
  have spec (x : ℝ) (hx : x ∈ Ico a b) :
      HasDerivWithinAt F (d x) (Ici x) x ∧ d x ≤ 0 := by
    unfold d
    rw [dite_eq_left hx]
    exact (h x hx).choose_spec
  have hc : ContinuousOn F (Icc a b) := hf.sub hg
  have hle : F b ≤ F a := image_le_of_deriv_right_le_deriv_boundary
    (f' := d) (B := fun _ => F a) (B' := fun _ => 0)
    hc (fun x hx => (spec x hx).1) le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const x (Ici x) (F a))
    (fun x hx => (spec x hx).2) (right_mem_Icc.mpr hab)
  unfold F at hle
  linarith only [hle]

/-- A nonnegative right derivative gives order on the whole closed interval. -/
theorem ordered (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ d, HasDerivWithinAt g d (Ici x) x ∧ 0 ≤ d) :
    MonotoneOn g (Icc a b) := by
  intro x hx y hy hxy
  have hc := hg.mono (Icc_subset_Icc hx.1 hy.2)
  have h : (0 : ℝ) - 0 ≤ g y - g x := by
    refine increment_le (f := fun _ => 0) hxy continuousOn_const hc ?_
    intro z hz
    obtain ⟨d,dg,hle⟩ := hd z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩
    exact ⟨0,d,hasDerivWithinAt_const _ _ _,dg,hle⟩
  simpa using h

/-- Two-sided increment estimate using a single majorant. -/
theorem abs_increment_le (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ d e, HasDerivWithinAt f d (Ici x) x ∧
      HasDerivWithinAt g e (Ici x) x ∧ |d| ≤ e) :
    |f b - f a| ≤ g b - g a := by
  have hp := increment_le hab hf hg (by
    intro x hx
    obtain ⟨d,e,df,dg,h⟩ := hd x hx
    exact ⟨d,e,df,dg,(le_abs_self d).trans h⟩)
  have hm := increment_le hab hf.neg hg (by
    intro x hx
    obtain ⟨d,e,df,dg,h⟩ := hd x hx
    exact ⟨-d,e,df.neg,dg,(neg_le_abs d).trans h⟩)
  change -f b - -f a ≤ _ at hm
  exact abs_le.mpr ⟨by linarith only [hm],hp⟩

/-- First-exit principle. A bound conditional on staying in the open
neighborhood extends to every point when the total budget is small. -/
theorem no_exit {E : ℝ} (hf : ContinuousOn f (Icc a b))
    (hsmall : E < r)
    (hbound : ∀ y ∈ Icc a b, (∀ x ∈ Ico a y, |f x - c| < r) → |f y - c| ≤ E) :
    ∀ y ∈ Icc a b, |f y - c| ≤ E := by
  let bad := Icc a b ∩ (fun x => |f x - c|) ⁻¹' Ici r
  have hc : ContinuousOn (fun x => |f x - c|) (Icc a b) :=
    (hf.sub continuousOn_const).abs
  have closed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hempty : ¬bad.Nonempty := by
    intro hne
    obtain ⟨z,hz,hmin⟩ :=
      (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isMinOn
        hne continuousOn_id
    have H := hbound z hz.1 (by
      intro x hx
      by_contra! h
      have hzx : z ≤ x := hmin (show x ∈ bad from ⟨⟨hx.1,hx.2.le.trans hz.1.2⟩,h⟩)
      exact hx.2.not_ge hzx)
    exact (H.trans_lt hsmall).not_ge hz.2
  intro y hy
  refine hbound y hy ?_
  intro x hx
  by_contra! h
  exact hempty ⟨x, ⟨hx.1,hx.2.le.trans hy.2⟩, h⟩

/-- Up to a possible first exit only the local rate estimate is needed.
There is no bound on b-a in the conclusion. -/
theorem local_to_global (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hm : MonotoneOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, |f x - c| < r →
      ∃ d e, HasDerivWithinAt f d (Ici x) x ∧
        HasDerivWithinAt g e (Ici x) x ∧ |d| ≤ e)
    (hs : g b - g a + |f a - c| < r) :
    ∀ y ∈ Icc a b, |f y - c| ≤ g b - g a + |f a - c| := by
  apply no_exit hf hs
  intro y hy hstay
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
  have h := abs_increment_le hy.1 (hf.mono hsub) (hg.mono hsub) (fun x hx =>
    hd x ⟨hx.1,hx.2.trans_le hy.2⟩ (hstay x hx))
  have hyb := hm hy (right_mem_Icc.mpr (hy.1.trans hy.2)) hy.2
  linarith only [abs_sub_le (f y) (f a) c, h, hyb]

end Estimates

end KerrGaps.Rigidity
