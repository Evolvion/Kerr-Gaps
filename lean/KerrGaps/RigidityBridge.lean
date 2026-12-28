import KerrGaps.RigidityBridgeFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport of the quantitative spin gap into the rigidity theorem

Rather than differentiating the joined comparison at a crossing, solve
a scalar linear equation backwards from the same scaled value at time
zero. Its solution dominates the scaled joined gap on the whole past by
the two closed-piece comparison. Thus it is positive and can be used as
the error in the rigidity argument, even at grazing or repeated joins.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp
open scoped Topology

/-- The extension by the value at zero is only used to take ordinary
derivatives of the integral. The proof uses times x ≤ 0. -/
def integrand (p : Region.Path) (z : ℝ) : ℝ :=
  Real.exp (16*z) * (4 * (control (p.A (min z 0)) - p.t (min z 0)))

def factor (m : ℝ) := 4 / strength m

def error (m : ℝ) (c : Reference) (p : Region.Path) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-16*x) * (factor m * raw c p q 0 + ∫ z in (0 : ℝ)..x, integrand p z)

variable {c : Reference} {p : Region.Path} {q : ℝ → ℝ} {x m : ℝ}

theorem factor_pos (hm : 0 < m) : 0 < factor m := by
  unfold factor strength
  positivity

theorem error_zero : error m c p q 0 = factor m * raw c p q 0 := by simp [error]

/-- Comparison of a scaled branch with the auxiliary error. -/
private theorem difference_rate {u : ℝ → ℝ} {S : Set ℝ} {d : ℝ}
    (hm : 0 < m)
    (hu : HasDerivWithinAt u d S x)
    (hd : strength m * (control (p.A x) - p.t x) ≤ d + 16 * u x)
    (he : HasDerivAt (error m c p q)
      (4 * (control (p.A x) - p.t x) - 16 * error m c p q x) x) :
    ∃ r ≥ -16 * (factor m * u x - error m c p q x),
      HasDerivWithinAt (fun z => factor m * u z - error m c p q z) r S x := by
  refine ⟨_,?_,(hu.const_mul (factor m)).fun_sub he.hasDerivWithinAt⟩
  have hs : 0 < strength m := by unfold strength; positivity
  have hl := mul_le_mul_of_nonneg_left hd (factor_pos hm).le
  rw [← mul_assoc,show factor m * strength m = 4 from div_mul_cancel₀ _ hs.ne'] at hl
  linarith only [hl]

namespace History

variable (f : History c p q)
include f

theorem continuous_integrand : Continuous (integrand p) := by
  have hc : Continuous (fun x : ℝ => min x 0) := continuous_id.min continuous_const
  have ha := f.flow.ca.comp_continuous hc (fun x => min_le_right x 0)
  have ht := f.flow.ct.comp_continuous hc (fun x => min_le_right x 0)
  have hcontrol : Continuous control := ((continuous_id.pow 2).sub continuous_const).sqrt.min
    ((continuous_id.add continuous_const).div_const 2)
  exact (continuous_const.mul continuous_id).rexp.mul
    (((hcontrol.comp ha).sub ht).const_mul 4)

theorem error_derivative (m x : ℝ) :
    HasDerivAt (error m c p q)
      (Real.exp (-16*x) * integrand p x - 16 * error m c p q x) x := by
  have hi := f.continuous_integrand
  have hd := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 x)
    (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have he := ((hasDerivAt_id' x).const_mul (-16)).exp
  apply (he.fun_mul (hd.const_add (factor m * raw c p q 0))).congr_deriv
  unfold error
  ring

theorem error_rate (m : ℝ) (hx : x ≤ 0) :
    HasDerivAt (error m c p q)
      (4 * (control (p.A x) - p.t x) - 16 * error m c p q x) x := by
  have he := f.error_derivative m x
  unfold integrand at he
  rw [min_eq_left hx,← mul_assoc,← Real.exp_add,show -16*x+16*x = 0 by ring,
    Real.exp_zero,one_mul] at he
  exact he

theorem error_cont (m : ℝ) : Continuous (error m c p q) :=
  continuous_iff_continuousAt.mpr (fun x => (f.error_derivative m x).continuousAt)

/-- In particular the integral cost on any incoming interval is bounded
by the scaled gap at zero. No derivative of the joined level is assumed. -/
theorem dominates (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    (hx : x ≤ 0) : factor m * raw c p q x ≤ error m c p q x := by
  by_contra! hbad
  let L := fun z => factor m * left c p q z - error m c p q z
  let U := fun z => factor m * right c p q z - error m c p q z
  have formula (z : ℝ) :
      (if p.A z ≤ 5/3 then L z else U z) = factor m * raw c p q z - error m c p q z := by
    unfold raw L U
    split <;> rfl
  have hl : ContinuousOn L (Icc x 0 ∩ p.A ⁻¹' Iic (5/3)) :=
    ((f.left_cont.const_mul _).sub (f.error_cont m).continuousOn).mono
      (inter_subset_inter Icc_subset_Iic_self (Subset.refl _))
  have hu : ContinuousOn U (Icc x 0 ∩ p.A ⁻¹' Ici (5/3)) :=
    ((f.right_cont.const_mul _).sub (f.error_cont m).continuousOn).mono
      (inter_subset_inter Icc_subset_Iic_self (Subset.refl _))
  have hstart : 0 < if p.A x ≤ 5/3 then L x else U x := by
    rw [formula]
    exact sub_pos.mpr hbad
  have hfinal := Join.joined (k := fun _ => -16) hx (f.flow.ca.mono Icc_subset_Iic_self)
    continuousOn_const hl hu
    (by intro z _ hz; unfold L U; rw [match_gap hz])
    (by
      intro z hz ha
      obtain ⟨d,h₁,h₂⟩ := f.left_rate hm hc hz.2 ha
      exact difference_rate hm h₁ h₂ (f.error_rate m hz.2.le))
    (by
      intro z hz ha
      obtain ⟨d,h₁,h₂⟩ := f.right_rate m hz.2 ha
      exact difference_rate hm h₁ h₂ (f.error_rate m hz.2.le)) hstart
  rw [formula,error_zero,sub_self] at hfinal
  exact lt_irrefl _ hfinal

/-- Construct the entire input for inward propagation, including the
scaled forcing, upper metric derivative and regularity. Only the
reference A trajectory and its crossing value are supplied separately. -/
theorem passage (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    {R : ℝ → ℝ} (hcross : p.A 0 = R 0)
    (hr : ContinuousOn R (Iic 0)) (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (hdr : ∀ z < 0, HasDerivWithinAt R (drift (R z)) (Ici z) z) :
    Passage p.A p.t (error m c p q) (fun z => p.A z - p.t z) R 16 where
  damping := by norm_num
  cross := hcross
  ca := f.flow.ca
  cr := hr
  ce := (f.error_cont m).continuousOn
  domain z hz := ⟨(f.flow.low z hz).le,(hrange z hz).1,
    (mul_pos (factor_pos hm) (f.positive hz)).le.trans (f.dominates hm hc hz)⟩
  matter z hz := ⟨(f.flow.post z hz.le).le,f.capped hz.le⟩
  da := f.flow.da
  dr := hdr
  forcing z hz := ⟨_,(f.error_rate m hz.le).hasDerivWithinAt,by linarith⟩
  range z hz := ⟨(f.flow.high z hz).le,(hrange z hz).2⟩
  ch := f.flow.ca.sub f.flow.ct
  relation _ _ := rfl
  cap _ hz := f.capped hz
  slope _ hz := f.metric_slope hz

end History
end KerrGaps.Rigidity.Bridge
