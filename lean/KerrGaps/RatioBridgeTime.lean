import KerrGaps.Sharp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Moving a logarithmic flow to the closed unit interval

The geometric coordinate, dipole and electric flux have continuous
right hand sides. A one-sided mean-value bound gives their incoming
derivatives, also at the surface. The matter derivative is never
continued through a phase boundary in this argument.
-/

noncomputable section
namespace KerrGaps.RatioBridge

open Set Filter
open scoped Topology

variable {f d : ℝ → ℝ} {R x l : ℝ}

/-- The right derivative of f is continuous up to the endpoint. Thus
its incoming derivative is the same, including at the endpoint itself. -/
theorem incoming (hf : ContinuousOn f (Iic R)) (hc : ContinuousOn d (Iic R))
    (hd : ∀ y < R, HasDerivWithinAt f (d y) (Ici y) y) (hx : x ≤ R) :
    HasDerivWithinAt f (d x) (Iic x) x := by
  apply hasDerivWithinAt_Iio_iff_Iic.mp
  apply (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Iio x by simp)).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto d (𝓝[≤] x) (𝓝 (d x)) :=
    (hc x hx).mono_left (nhdsWithin_mono _ (Iic_subset_Iic.mpr hx))
  obtain ⟨a, ha, hnear⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (Metric.tendsto_nhds.mp ht (ε/2) (half_pos he))
  filter_upwards [Ioo_mem_nhdsLT ha] with y hy
  let g := fun z => f z - d x*z
  have hsub : Icc y x ⊆ Iic R := fun _ h => h.2.trans hx
  have hg : ContinuousOn g (Icc y x) :=
    (hf.mono hsub).sub (continuousOn_const.mul continuousOn_id)
  have hg' (z : ℝ) (hz : z ∈ Ico y x) :
      HasDerivWithinAt g (d z - d x) (Ici z) z := by
    convert (hd z (hz.2.trans_le hx)).fun_sub
      (((hasDerivAt_id' z).const_mul (d x)).hasDerivWithinAt) using 1
    ring
  have hbound (z : ℝ) (hz : z ∈ Ico y x) : ‖d z-d x‖ ≤ ε/2 := by
    have h : dist (d z) (d x) < ε/2 := hnear ⟨hy.1.le.trans hz.1, hz.2.le⟩
    rw [dist_eq_norm] at h
    exact h.le
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hg hg' hbound x
    (right_mem_Icc.mpr hy.2.le)
  have hp := sub_pos.mpr hy.2
  have heq : slope f x y - d x = (g x-g y)/(x-y) := by
    rw [slope_def_field]
    unfold g
    have hn := (sub_neg.mpr hy.2).ne
    field_simp
    ring
  rw [dist_eq_norm, heq, norm_div, Real.norm_of_nonneg hp.le]
  exact (div_lt_iff₀ hp).mpr (h.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp))

/-- The surface is u=1 and logarithmic time is R+log u. -/
def time (R u : ℝ) : ℝ := R + Real.log u
def close (R : ℝ) (f : ℝ → ℝ) (l u : ℝ) : ℝ := if u = 0 then l else f (time R u)

theorem close_zero (R : ℝ) (f : ℝ → ℝ) (l : ℝ) : close R f l 0 = l := by simp [close]

theorem close_pos (R : ℝ) (f : ℝ → ℝ) (l : ℝ) (hx : 0 < x) :
    close R f l x = f (time R x) := by simp [close, hx.ne']

theorem close_one (R : ℝ) (f : ℝ → ℝ) (l : ℝ) : close R f l 1 = f R := by
  simp [close, time]

theorem time_le (R : ℝ) (hx : x ∈ Ioc 0 1) : time R x ≤ R :=
  add_le_of_nonpos_right (Real.log_nonpos hx.1.le hx.2)

theorem time_lt (R : ℝ) (hx : x ∈ Ioo 0 1) : time R x < R :=
  add_lt_of_neg_right R (Real.log_neg hx.1 hx.2)

theorem time_center (R : ℝ) : Tendsto (time R) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (b-R))]
    with u hu
  unfold time
  linarith only [hu]

theorem close_continuous (hf : ContinuousOn f (Iic R)) (hl : Tendsto f atBot (𝓝 l)) :
    ContinuousOn (close R f l) (Icc 0 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with he | hp
  · rw [← he]
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    unfold ContinuousWithinAt
    rw [close_zero]
    apply (hl.comp (time_center R)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz using (close_pos R f l hz).symm
  have hg : ContinuousWithinAt (time R) (Ioc 0 1) u :=
    (continuousAt_const.add (Real.continuousAt_log hp.ne')).continuousWithinAt
  have hs : MapsTo (time R) (Ioc 0 1) (Iic R) := fun _ hz => time_le R hz
  have hc := (hf _ (time_le R ⟨hp, hu.2⟩)).comp hg hs
  have hm : Ioc 0 1 ∈ 𝓝[Icc 0 1] u := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)]
      with z hz hz' using ⟨hz', hz.2⟩
  exact (hc.congr (fun _ hz => close_pos R f l hz.1) (close_pos R f l hp)).mono_of_mem_nhdsWithin hm

theorem close_derivative (hf : ContinuousOn f (Iic R)) (hc : ContinuousOn d (Iic R))
    (hd : ∀ y < R, HasDerivWithinAt f (d y) (Ici y) y) (l : ℝ) (hx : x ∈ Ioc 0 1) :
    HasDerivWithinAt (close R f l) (d (time R x)/x) (Iic x) x := by
  have hg : HasDerivWithinAt (time R) (1/x) (Ioc 0 x) x :=
    by rw [one_div]; exact ((Real.hasDerivAt_log hx.1.ne').const_add R).hasDerivWithinAt
  have hs : MapsTo (time R) (Ioc 0 x) (Iic (time R x)) :=
    fun z hz => add_le_add_right (Real.log_le_log hz.1 hz.2) R
  have he := (incoming hf hc hd (time_le R hx)).comp x hg hs
  rw [← mul_one_div (d (time R x)) x]
  exact (he.congr (fun _ hz => close_pos R f l hz.1)
    (close_pos R f l hx.1)).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hx.1)

end KerrGaps.RatioBridge
end
