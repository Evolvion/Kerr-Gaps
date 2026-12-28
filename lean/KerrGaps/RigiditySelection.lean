import KerrGaps.RigidityRiccati

/-!
# Response convergence at the normalized crossing

The geometry converges only on fixed time intervals. This is sufficient
to control the Riccati remainder there, since the *reference* control
is bounded away from zero over the entire incoming history.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

theorem drift_nonpos {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 3) : drift a ≤ 0 := by
  have hp := zero_lt_one.trans_le ha
  rw [drift_eq ha]
  refine max_le ?_ ?_
  · rw [sub_nonpos,div_le_iff₀ hp]
    nlinarith
  · rw [sub_nonpos,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a+1 by positivity)]

theorem control_lower {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 3) :
    a - 1 ≤ control a := by
  apply le_min
  · apply (Real.le_sqrt (by linarith) (by nlinarith)).mpr
    nlinarith
  · linarith

theorem Passage.reference_lower {A t e h R : ℝ → ℝ} {K : ℝ}
    (p : Passage A t e h R K) {x : ℝ} (hx : x ≤ 0) :
    R 0 - 1 ≤ control (R x) := by
  have hm : MonotoneOn (-R) (Icc x 0) := by
    refine ordered (p.cr.neg.mono Icc_subset_Iic_self) ?_
    intro z hz
    have hu := drift_nonpos (p.domain z hz.2.le).2.1 (p.range z hz.2.le).2
    exact ⟨_,(p.dr z hz.2).neg,neg_nonneg.mpr hu⟩
  have hg := neg_le_neg_iff.mp (show -R x ≤ -R 0 from
    hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)
  exact (sub_le_sub hg le_rfl).trans
    (control_lower (p.domain x hx).2.1 (p.range x hx).2)

variable {A t e h : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {K : ℝ}

theorem Passage.approach
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Ico a 0, |A n x - R x| < ε ∧ |t n x - control (R x)| < ε := by
  have hu := Interior.convergence (p.mono fun _ pn => pn.toInterior) he a (ε/2)
    (by positivity)
  have hv := Passage.metric_limit p he a (ε/2) (by positivity)
  filter_upwards [p,hu,hv] with n hn h₁ h₂
  intro x hx
  have hx' := Ico_subset_Icc_self hx
  have hp := (hn.domain x hx.2.le).2.2
  have h₃ := h₁ x hx'
  have h₄ := h₂ x hx'
  unfold metric at h₄
  rw [hn.relation _ hx.2.le] at h₄
  refine ⟨by linarith only [hp,h₃,hε],abs_lt.mpr ?_⟩
  obtain ⟨hl,hu'⟩ := abs_lt.mp h₄
  constructor <;> linarith only [hp,h₃,hl,hu',le_abs_self (A n x - R x),
    neg_le_abs (A n x - R x)]

namespace Law

variable {b : ℕ → ℝ → ℝ} {B : ℝ → ℝ} {P : Law} {d M c β : ℝ}

/-- The residual perturbation is small even though the actual slopes
are not yet known to converge. In both evaluations b is the same. -/
theorem small_remainder
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0))
    (hf : P.Regular d M c) (hd : 0 < d) (hu : 2*d ≤ R 0 - 1)
    (hb : ∀ᶠ n in atTop, P.Solution (A n) (t n) (b n) M)
    (hβ : 0 < β) (hB : ∀ x ≤ 0, β ≤ B x)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Ico a 0,
      |P.remainder (A n) (t n) R (fun z => control (R z)) (b n) B x| < ε := by
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.cont) (ε*β) (by positivity)
  have hconv := Passage.approach p he a (lt_min hd hδ)
  filter_upwards [p,hb,hconv] with n hn hs hv
  intro x hx
  obtain ⟨ha,hr,_⟩ := hn.domain x hx.2.le
  obtain ⟨ha',hr'⟩ := hn.range x hx.2.le
  obtain ⟨hb₀,hb₁⟩ := hs.range x hx.2.le
  obtain ⟨h₁,h₂⟩ := hv x hx
  have hd' := hu.trans (hn.reference_lower hx.2.le)
  have ht₀ : d ≤ t n x := by linarith only [hd',(abs_lt.mp (lt_min_iff.mp h₂).1).1]
  have ht₁ := (hn.cap x hx.2.le).trans ((control_bounds ha).2.trans ha')
  have hs₀ : d ≤ control (R x) := by linarith only [hd',hd]
  have hs₁ := (control_bounds hr).2.trans hr'
  have h₃ := hU (A n x,t n x,b n x) ⟨⟨ha,ht₀,hb₀⟩,⟨ha',ht₁,hb₁⟩⟩
    (R x,control (R x),b n x) ⟨⟨hr,hs₀,hb₀⟩,⟨hr',hs₁,hb₁⟩⟩ (by
      simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
      exact ⟨(lt_min_iff.mp h₁).2,(lt_min_iff.mp h₂).2,hδ⟩)
  rw [Real.dist_eq] at h₃
  have hbp := hβ.trans_le (hB x hx.2.le)
  unfold remainder
  rw [abs_div,abs_of_pos hbp]
  exact (div_lt_iff₀ hbp).mpr
    (h₃.trans_le (mul_le_mul_of_nonneg_left (hB x hx.2.le) hε.le))

/-- The selected slope at the crossing is forced by the equations and
bounds on the incoming half-line, with no initial limit prescribed. -/
theorem selection
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0))
    (hf : P.Regular d M c) (hd : 0 < d) (hu : 2*d ≤ R 0 - 1) (hc : 0 < c)
    (hb : ∀ᶠ n in atTop, P.Solution (A n) (t n) (b n) M)
    (href : P.Solution R (fun x => control (R x)) B M)
    (hβ : 0 < β) (hB : ∀ x ≤ 0, β ≤ B x) :
    Tendsto (fun n => b n 0) atTop (𝓝 (B 0)) := by
  let S := fun x => control (R x)
  let w := fun n => relative (b n) B
  let k := fun n => P.damping R S (b n) B
  let r := fun n => P.remainder (A n) (t n) R S (b n) B
  have hp (x : ℝ) (hx : x ≤ 0) := hβ.trans_le (hB x hx)
  have hM := (hp 0 le_rfl).trans_le (href.range 0 le_rfl).2
  have hl : Tendsto (fun n => w n 0) atTop (𝓝 0) := by
    refine damped_limit (k := k) (r := r) (κ := c/M) (D := M/β+1)
      (by positivity) (by positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hb] with n hn
      exact (hn.cont.div href.cont (fun z hz => (hp z hz).ne')).sub continuousOn_const
    · filter_upwards [hb] with n hn
      intro x hx
      obtain ⟨h₀,h₁⟩ := hn.range x hx
      have hh := (div_le_div_of_nonneg_right h₁ (hp x hx).le).trans
        (div_le_div_of_nonneg_left hM.le hβ (hB x hx))
      unfold w relative
      refine abs_le.mpr ⟨?_,by linarith only [hh]⟩
      linarith only [div_nonneg h₀ (hp x hx).le,div_nonneg hM.le hβ.le]
    · filter_upwards [hb,p] with n hn pn
      intro x hx
      refine ⟨relative_rate hn href hx (hp x hx.le),?_⟩
      have hr : R x ∈ Icc (1 : ℝ) 3 := ⟨(pn.domain x hx.le).2.1,(pn.range x hx.le).2⟩
      have hs : d ≤ S x := (show d ≤ 2*d by linarith).trans
        (hu.trans (pn.reference_lower hx.le))
      have h₁ := (div_le_div_of_nonneg_left hc.le (hp x hx.le) (href.range x hx.le).2).trans
        (div_le_div_of_nonneg_right (hf.source _ _ hr hs) (hp x hx.le).le)
      exact h₁.trans (le_add_of_nonneg_right
        (mul_nonneg (hf.square _ _ hr hs) (hn.range x hx.le).1))
    · exact fun a _ _ hε => small_remainder p he hf hd hu hb hβ hB a hε
  have hz := (hl.add_const 1).mul_const (B 0)
  rw [zero_add,one_mul] at hz
  exact hz.congr' (Eventually.of_forall (fun n => by
    simp only [w,relative,sub_add_cancel,div_mul_cancel₀ _ (hp 0 le_rfl).ne']))

end Law
end KerrGaps.Rigidity
