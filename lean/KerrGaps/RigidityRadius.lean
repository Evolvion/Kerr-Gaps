import KerrGaps.RigidityMetric

/-!
# Transport of the radius in mass units into the interior

The initial value of y = r/M at time zero is obtained by exterior
normalization. A quantitative estimate of the logarithmic increment
transports it to each fixed earlier time.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- The normalized radial equation on the past half-line. -/
structure Radius (A h y : ℝ → ℝ) : Prop where
  cont : ContinuousOn y (Iic 0)
  pos : ∀ x ≤ 0, 0 < y x
  deriv : ∀ x < 0, HasDerivWithinAt y (y x * h x / A x) (Ici x) x

namespace Radius

variable {A R h y Y : ℝ → ℝ}

theorem log_cont (hy : Radius A h y) :
    ContinuousOn (fun x => Real.log (y x)) (Iic 0) :=
  hy.cont.log (fun x hx => (hy.pos x hx).ne')

theorem log_deriv (hy : Radius A h y) {x : ℝ} (hx : x < 0) :
    HasDerivWithinAt (fun z => Real.log (y z)) (h x / A x) (Ici x) x := by
  convert (hy.deriv x hx).log (hy.pos x hx.le).ne' using 1
  have hp := hy.pos x hx.le
  rw [div_right_comm, mul_div_cancel_left₀ _ hp.ne']

/-- The actual and reference logarithmic rates differ by at most
the sum of the two geometry errors. -/
theorem rate_error {a b h : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |h/a - metric b/b| ≤ |h - metric b| + |a-b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨hl,hu⟩ := control_bounds hb
  have h₀ : 0 ≤ metric b / b := div_nonneg (sub_nonneg.mpr hu) hb'.le
  have h₁ : metric b / b ≤ 1 := (div_le_one hb').mpr (sub_le_self _ hl)
  have he : h/a - metric b/b = ((h - metric b) - (metric b/b)*(a-b))/a := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos ha']
  refine (div_le_self (abs_nonneg _) ha).trans ?_
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg h₀]
  exact mul_le_of_le_one_left (abs_nonneg _) h₁

/-- Error estimate for the log radius across a fixed interval. -/
theorem log_increment (hy : Radius A h y) (hY : Radius R (fun x => metric (R x)) Y)
    {a ε : ℝ} (ha : a ≤ 0)
    (hclose : ∀ x ∈ Ico a 0, 1 ≤ A x ∧ 1 ≤ R x ∧
      |h x - metric (R x)| + |A x - R x| ≤ ε) :
    |Real.log (y a) - Real.log (Y a)| ≤
      |Real.log (y 0) - Real.log (Y 0)| + ε * (-a) := by
  let f := fun x => Real.log (y x) - Real.log (Y x)
  have hc : ContinuousOn f (Icc a 0) := (hy.log_cont.sub hY.log_cont).mono Icc_subset_Iic_self
  have hg : ContinuousOn (fun x => ε*x) (Icc a 0) := continuousOn_const.mul continuousOn_id
  have hh := abs_increment_le ha hc hg (by
    intro x hx
    obtain ⟨h₁,h₂,hu⟩ := hclose x hx
    refine ⟨_,_,(hy.log_deriv hx.2).fun_sub (hY.log_deriv hx.2),
      ((hasDerivAt_id' x).const_mul ε).hasDerivWithinAt,?_⟩
    rw [mul_one]
    exact (rate_error h₁ h₂).trans hu)
  have hl := abs_sub_le (f a) (f 0) 0
  rw [sub_zero,sub_zero,abs_sub_comm (f a) (f 0)] at hl
  change |f a| ≤ |f 0| + ε * (-a)
  linarith only [hh,hl]

theorem tendsto {A t e h y : ℕ → ℝ → ℝ} {K : ℝ}
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, Radius (A n) (h n) (y n))
    (hY : Radius R (fun x => metric (R x)) Y)
    (hzero : Tendsto (fun n => y n 0) atTop (𝓝 (Y 0)))
    {a : ℝ} (ha : a ≤ 0) :
    Tendsto (fun n => y n a) atTop (𝓝 (Y a)) := by
  have hlog := hzero.log (hY.pos 0 le_rfl).ne'
  have lim : Tendsto (fun n => Real.log (y n a)) atTop (𝓝 (Real.log (Y a))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d := ε / (4 * (1-a))
    have hd : 0 < d := div_pos hε (by linarith)
    have h₁ := Interior.convergence (p.mono fun _ pn => pn.toInterior) he a d hd
    have h₂ := Passage.metric_limit p he a d hd
    have h₃ := Metric.tendsto_nhds.mp hlog (ε/2) (by positivity)
    filter_upwards [p,hy,h₁,h₂,h₃] with n pn hn hA hh h₀
    rw [Real.dist_eq] at h₀ ⊢
    have hbound := log_increment hn hY ha (ε := 2*d) (by
      intro x hx
      obtain ⟨h₁',h₂',hg⟩ := pn.domain x hx.2.le
      refine ⟨h₁',h₂',?_⟩
      linarith only [hg,hA x (Ico_subset_Icc_self hx),hh x (Ico_subset_Icc_self hx)])
    have heq : d * (4 * (1-a)) = ε := div_mul_cancel₀ _ (by linarith)
    linarith only [hbound,h₀,heq,hd]
  have hlim := lim.rexp
  rw [Real.exp_log (hY.pos a ha)] at hlim
  exact hlim.congr' (hy.mono fun _ hn => Real.exp_log (hn.pos a ha))

end Radius
end KerrGaps.Rigidity
