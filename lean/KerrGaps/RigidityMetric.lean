import KerrGaps.RigidityInterior

/-!
# Recovering the radial metric from the spin defect

The upper derivative bound for h only propagates an excess to the
left. This suffices in class B because h is already at least A−s(A).
An excess lasting a fixed positive time would contradict smallness of
the spin gap. In particular no pointwise or uniform estimate for the
density is needed.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

theorem metric_continuous : Continuous metric := by
  unfold metric control
  exact continuous_id.sub (((continuous_id.pow 2).sub continuous_const).sqrt.min
    ((continuous_id.add continuous_const).div_const 2))

/-- The extra equation needed here is the one-sided estimate
ḣ=(z−E)/A ≤ 1/2. Finitely many density jumps cause no problem. -/
structure Passage (A t e h R : ℝ → ℝ) (K : ℝ) : Prop
    extends Interior A t e R K where
  range : ∀ x ≤ 0, A x ≤ 3 ∧ R x ≤ 3
  ch : ContinuousOn h (Iic 0)
  relation : ∀ x ≤ 0, h x = A x - t x
  cap : ∀ x ≤ 0, t x ≤ control (A x)
  slope : ∀ x < 0, ∃ d, HasDerivWithinAt h d (Ici x) x ∧ d ≤ 1/2

namespace Passage

variable {A t e h R : ℝ → ℝ} {K : ℝ}

theorem one_sided (p : Passage A t e h R K) {x z : ℝ} (hz : z ≤ x) (hx : x ≤ 0) :
    h x - h z ≤ (x-z)/2 := by
  have hc : ContinuousOn h (Icc z x) := p.ch.mono
    (fun _ hw => hw.2.trans hx)
  have he := increment_le (g := fun w => w / 2) hz hc
    (continuousOn_id.div_const _) (by
      intro w hw
      obtain ⟨d,hd,hu⟩ := p.slope w (hw.2.trans_le hx)
      exact ⟨d,_,hd,((hasDerivAt_id' w).div_const 2).hasDerivWithinAt,hu⟩)
  linarith only [he]

/-- At each endpoint x a positive metric error would force e to grow
on all of [x−η,x]. The estimates are uniform in the choice of x. -/
theorem metric_at (p : Passage A t e h R K)
    {x ε η : ℝ} (hx : x ≤ 0) (hη : 0 < η) (hsize : η ≤ ε)
    (hc : ∀ z ∈ Icc (x-η) x, |metric (A z) - metric (R x)| < ε)
    (he : ∀ z ∈ Icc (x-η) x, K * e z < ε)
    (hsmall : e x < ε * η) :
    |h x - metric (R x)| < 3 * ε := by
  have hleft := sub_le_self x hη.le
  apply abs_lt.mpr
  constructor
  · have hh := (abs_lt.mp (hc x (right_mem_Icc.mpr hleft))).1
    unfold metric at hh ⊢
    linarith only [hη,hsize,p.relation x hx,p.cap x hx,hh]
  · by_contra! hbad
    have d (z : ℝ) (hz : z ∈ Ico (x-η) x) :
        ∃ d, HasDerivWithinAt e d (Ici z) z ∧ ε ≤ d := by
      have hz' := Ico_subset_Icc_self hz
      have hzx := p.one_sided hz.2.le hx
      have hh := (abs_lt.mp (hc z hz')).2
      obtain ⟨d,hd,hd'⟩ := p.forcing z (hz.2.trans_le hx)
      refine ⟨d,hd,?_⟩
      unfold metric at hh hbad
      linarith only [hbad,hη,hsize,hzx,hh,hd',he z hz',hz.1,
        p.relation z (hz.2.le.trans hx)]
    have hi := increment_le (f := fun z => ε * z) hleft
      (continuousOn_const.mul continuousOn_id)
      (p.ce.mono (show Icc (x-η) x ⊆ Iic 0 from fun _ hz => hz.2.trans hx))
      (by
        intro z hz
        obtain ⟨d,hd,hl⟩ := d z hz
        refine ⟨_,d,((hasDerivAt_id' z).const_mul ε).hasDerivWithinAt,hd,?_⟩
        simpa using hl)
    linarith only [hi,hsmall,(p.domain (x-η) (hleft.trans hx)).2.2]

section Sequence

variable {A t e h : ℕ → ℝ → ℝ}

/-- The reference ceiling evaluated on the moving metrics converges
uniformly on compact intervals by continuity on [1,3]. -/
theorem equilibrium (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) (a : ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a 0, |metric (A n x) - metric (R x)| < ε := by
  intro ε hε
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (1 : ℝ)) (b := 3)).uniformContinuousOn_of_continuous
      metric_continuous.continuousOn) ε hε
  have hconv := Interior.convergence (p.mono fun _ pn => pn.toInterior) he a d hd
  filter_upwards [p,hconv] with n pn hn
  intro x hx
  obtain ⟨ha,hr,hg⟩ := pn.domain x hx.2
  obtain ⟨hu,hv⟩ := pn.range x hx.2
  rw [← Real.dist_eq]
  exact hδ _ ⟨ha,hu⟩ _ ⟨hr,hv⟩ (by rw [Real.dist_eq]; linarith only [hg,hn x hx])

/-- Uniform h convergence on each compact interval, including the
crossing. Only an upper derivative bound is used for h. -/
theorem metric_limit (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) (a : ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a 0, |h n x - metric (R x)| < ε := by
  intro ε hε
  obtain ⟨j,hj⟩ := p.exists
  let u := ε / 4
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 < K := by linarith only [hj.damping]
  have hcr : ContinuousOn (fun z => metric (R z)) (Icc (a-1) 0) :=
    metric_continuous.comp_continuousOn (hj.cr.mono Icc_subset_Iic_self)
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcr) (u/2) (by positivity)
  let η := min 1 (min u (d/2))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := min_le_left _ _
  have h₂ : η ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η < d := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith only [hd])
  have hE := Interior.convergence (p.mono fun _ pn => pn.toInterior) he (a-1)
    (min (u/K) (u*η)) (by positivity)
  filter_upwards [p,hE,equilibrium p he (a-1) (u/2) (by positivity)] with n pn hn hm
  intro x hx
  have sub : Icc (x-η) x ⊆ Icc (a-1) 0 :=
    Icc_subset_Icc (by linarith only [hx.1,h₁]) hx.2
  have hx' : x ∈ Icc (a-1) 0 := sub (right_mem_Icc.mpr (sub_le_self x hη.le))
  have hxl : 3 * u < ε := by unfold u; linarith
  refine lt_trans (pn.metric_at hx.2 hη h₂ ?_ ?_ ?_) hxl
  · intro z hz
    have hzx : dist z x < d := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hz.1,hz.2,h₃,hη]
    have h' : |metric (R z) - metric (R x)| < u/2 := by
      rw [← Real.dist_eq]
      exact hδ _ (sub hz) _ hx' hzx
    linarith only [h',hm z (sub hz), abs_sub_le (metric (A n z)) (metric (R z)) (metric (R x))]
  · intro z hz
    have hl := (lt_min_iff.mp (hn z (sub hz))).1
    rw [lt_div_iff₀ hk] at hl
    linarith only [hl,mul_nonneg (abs_nonneg (A n z - R z)) hk.le]
  · linarith only [(lt_min_iff.mp (hn x hx')).2,abs_nonneg (A n x - R x)]

theorem tendsto_metric (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) {x : ℝ} (hx : x ≤ 0) :
    Tendsto (fun n => h n x) atTop (𝓝 (metric (R x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [metric_limit p he x ε hε] with n hn
  rw [Real.dist_eq]
  exact hn x (left_mem_Icc.mpr hx)

end Sequence
end Passage
end KerrGaps.Rigidity
