import KerrGaps.RigidityLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The radius scale from the exterior comparison

Write y = r/M and H = A − V. In place of separately integrating the lapse
and the equation for ρV/M, use log(yVH), which vanishes in vacuum.
Its derivative lies between 0 and twice the geometric deficit
(V²−t²)/V². This gives the same normalization for the spin and axial
sequences without knowing the location of the pressure zero.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- Twice the geometric deficit per unit normalized time. -/
def defect (V t : ℝ) : ℝ := 2 * (V^2 - t^2) / V^2

/-- The locally determined compactness c = V(A−V) would satisfy yc = 1
in vacuum. Use its logarithmic discrepancy also in the matter region. -/
def logScale (y V A : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (y x * (V x * (A x - V x)))

/-- The rate identity uses the exact radial equations, including the
lapse correction (V−t)(V+2t)/(AV). -/
theorem scale_deriv {x t : ℝ} {y V A : ℝ → ℝ}
    (hy : 0 < y x) (hv : 0 < V x) (ha : V x < A x)
    (dy : HasDerivWithinAt y (y x * (A x - t) / A x) (Ici x) x)
    (dv : HasDerivWithinAt V ((V x ^ 2 - 2*t^2) / V x) (Ici x) x)
    (da : HasDerivWithinAt A ((V x ^ 2 - 2*t^2) / A x) (Ici x) x) :
    HasDerivWithinAt (logScale y V A)
      (defect (V x) t - (V x - t) * (V x + 2*t) / (A x * V x)) (Ici x) x := by
  have ha' := hv.trans ha
  have hh := sub_pos.mpr ha
  have hp := mul_pos hy (mul_pos hv hh)
  unfold logScale
  convert (dy.fun_mul (dv.fun_mul (da.fun_sub dv))).log hp.ne' using 1
  unfold defect
  field_simp
  ring

theorem scale_bounds {A V t : ℝ} (hv : 0 < V) (ha : V < A)
    (ht : 0 ≤ t) (hu : t ≤ V) :
    0 ≤ defect V t - (V-t)*(V+2*t)/(A*V) ∧
      defect V t - (V-t)*(V+2*t)/(A*V) ≤ defect V t := by
  have ha' := hv.trans ha
  have hd := sub_nonneg.mpr hu
  constructor
  · apply sub_nonneg.mpr
    unfold defect
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := sub_nonneg.mpr ha.le
    have hi : 0 ≤ (V-t)*V*(2*(A-V)*(V+t)+V^2) := by positivity
    linarith only [hi]
  · exact sub_le_self _ (by positivity)

/-- The normalized background from the last crossing to a vacuum point. -/
structure Geometry (T : ℝ) (y V A t : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  cy : ContinuousOn y (Icc 0 T)
  cv : ContinuousOn V (Icc 0 T)
  ca : ContinuousOn A (Icc 0 T)
  positive : ∀ x ∈ Icc 0 T, 0 < y x ∧ 0 < V x ∧ V x < A x
  matter : ∀ x ∈ Ico 0 T, 0 ≤ t x ∧ t x ≤ V x
  dy : ∀ x ∈ Ico 0 T, HasDerivWithinAt y (y x * (A x - t x) / A x) (Ici x) x
  dv : ∀ x ∈ Ico 0 T, HasDerivWithinAt V ((V x ^ 2 - 2 * t x ^ 2) / V x) (Ici x) x
  da : ∀ x ∈ Ico 0 T, HasDerivWithinAt A ((V x ^ 2 - 2 * t x ^ 2) / A x) (Ici x) x
  vacuum : y T * (V T * (A T - V T)) = 1

/-- A response controls the geometry through a multiple of its own rate. -/
structure Budget (T : ℝ) (V t g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Icc 0 T)
  rate : ∀ x ∈ Ico 0 T, ∃ d, HasDerivWithinAt g d (Ici x) x ∧ defect (V x) (t x) ≤ d

namespace Geometry

variable {T : ℝ} {y V A t g : ℝ → ℝ}

theorem log_cont (h : Geometry T y V A t) :
    ContinuousOn (logScale y V A) (Icc 0 T) := by
  refine (h.cy.mul (h.cv.mul (h.ca.sub h.cv))).log ?_
  intro x hx
  obtain ⟨hy,hv,ha⟩ := h.positive x hx
  exact (mul_pos hy (mul_pos hv (sub_pos.mpr ha))).ne'

theorem log_rate (h : Geometry T y V A t) {x : ℝ} (hx : x ∈ Ico 0 T) :
    ∃ d, HasDerivWithinAt (logScale y V A) d (Ici x) x ∧
      0 ≤ d ∧ d ≤ defect (V x) (t x) := by
  obtain ⟨hy,hv,ha⟩ := h.positive x (Ico_subset_Icc_self hx)
  obtain ⟨ht,hu⟩ := h.matter x hx
  exact ⟨_,scale_deriv hy hv ha (h.dy x hx) (h.dv x hx) (h.da x hx),
    scale_bounds hv ha ht hu⟩

/-- A uniform two-sided estimate on the entire exterior tail. -/
theorem scale (h : Geometry T y V A t) (hb : Budget T V t g)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    -(g T - g 0) ≤ logScale y V A x ∧ logScale y V A x ≤ 0 := by
  have hz : logScale y V A T = 0 := by simp [logScale,h.vacuum]
  have hm : MonotoneOn (logScale y V A) (Icc 0 T) := by
    refine ordered h.log_cont ?_
    intro z hZ
    obtain ⟨d,hd,hn,_⟩ := h.log_rate hZ
    exact ⟨d,hd,hn⟩
  have ha := hm (left_mem_Icc.mpr h.time) hx hx.1
  have hc := hm hx (right_mem_Icc.mpr h.time) hx.2
  have hd := increment_le h.time h.log_cont hb.cont (by
    intro z hZ
    obtain ⟨d,hd,_,hu⟩ := h.log_rate hZ
    obtain ⟨e,he,hb'⟩ := hb.rate z hZ
    exact ⟨d,e,hd,he,hu.trans hb'⟩)
  exact ⟨by linarith only [hz,ha,hd],hc.trans_eq hz⟩

/-- The deviation from exponential decay of V has derivative equal to
the defect itself. It is uniformly controlled even for long tails. -/
theorem decay (h : Geometry T y V A t) (hb : Budget T V t g)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    0 ≤ Real.log (V x) + x - Real.log (V 0) ∧
      Real.log (V x) + x - Real.log (V 0) ≤ g T - g 0 := by
  let f := fun z => Real.log (V z) + z
  have cf : ContinuousOn f (Icc 0 T) :=
    (h.cv.log (fun z hz => (h.positive z hz).2.1.ne')).add continuousOn_id
  have df (z : ℝ) (hz : z ∈ Ico 0 T) :
      HasDerivWithinAt f (defect (V z) (t z)) (Ici z) z := by
    have hv := (h.positive z (Ico_subset_Icc_self hz)).2.1
    convert ((h.dv z hz).log hv.ne').fun_add (hasDerivAt_id' z).hasDerivWithinAt using 1
    unfold defect
    field_simp
    ring
  have hm : MonotoneOn f (Icc 0 T) := by
    refine ordered cf ?_
    intro z hz
    obtain ⟨ht,hu⟩ := h.matter z hz
    have hp := sub_nonneg.mpr (pow_le_pow_left₀ ht hu 2)
    exact ⟨_,df z hz,by unfold defect; positivity⟩
  have ha := hm (left_mem_Icc.mpr h.time) hx hx.1
  have hc := hm hx (right_mem_Icc.mpr h.time) hx.2
  have hd := increment_le h.time cf hb.cont (by
    intro z hz
    obtain ⟨e,he,hb'⟩ := hb.rate z hz
    exact ⟨_,e,df z hz,he,hb'⟩)
  change 0 ≤ f x - Real.log (V 0) ∧ f x - Real.log (V 0) ≤ _
  have hz : f 0 = Real.log (V 0) := by simp [f]
  constructor <;> linarith only [hz,ha,hc,hd]

end Geometry

/-- Estimate of the common geometric deficit in both comparisons. -/
theorem defect_le {V t : ℝ} (hv : 0 < V) :
    defect V t ≤ 4 * (V-t) / V := by
  unfold defect
  apply (div_le_div_iff₀ (by positivity) hv).mpr
  linarith only [mul_nonneg hv.le (sq_nonneg (V-t))]

/-- The axial budget follows from the contact and Wronskian estimates
for any order p = 2ℓ+1. The factor A is bounded by three. -/
theorem axial_rate {A V t a d c₁ c₂ : ℝ} {p : ℕ}
    (ha : 0 < A) (hu : A ≤ 3) (hv : 0 < V) (hv' : V ≤ 1) (ht : t ≤ V)
    (hp : 1 ≤ p) (hc : 0 < c₂) (hpos : 0 < a) (hw : a ≤ c₁ * V^p)
    (hcontact : c₂ * (V-t) ≤ A * a * d) :
    defect V t ≤ (12 * c₁ / c₂) * d := by
  have hd := nonneg_of_mul_nonneg_right
    ((mul_nonneg hc.le (sub_nonneg.mpr ht)).trans hcontact) (mul_pos ha hpos)
  have hc₁ := pos_of_mul_pos_left (hpos.trans_le hw) (pow_nonneg hv.le _)
  have hp' : V^p ≤ V := by simpa using pow_le_pow_of_le_one hv.le hv' hp
  have h₁ := hw.trans (mul_le_mul_of_nonneg_left hp' hc₁.le)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hu h₁ hpos.le (by norm_num)) hd
  refine (defect_le hv).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hv hc).mpr
  linarith only [hcontact,h₂]

/-- The spin budget follows from the reciprocal inertia bound and the
local lower rate of the matched spin. -/
theorem Tail.Estimates.budget {s : Tail} {K δ I : ℝ}
    (h : s.Estimates K δ) (hI : 0 < I) (hs : (2 * I)⁻¹ ≤ s.floorI K δ) :
    Budget s.stop s.V s.t (fun x => 20 * K * (2 * I)^2 * s.q x) := by
  refine ⟨continuousOn_const.mul h.cq, ?_⟩
  intro x hx
  obtain ⟨hv,hu,_,ht⟩ := h.geometry x hx
  refine ⟨_,(h.derivQ x hx).const_mul _, (defect_le hv).trans ?_⟩
  have hp := h.dq_nonneg hx
  have hk := h.pos
  have hv' : s.V x^5 ≤ 5 :=
    (pow_le_pow_left₀ hv.le hu 5).trans (by norm_num)
  apply (div_le_iff₀ hv).mpr
  linarith only [h.source hI hs hx, mul_le_mul_of_nonneg_left hv'
    (show 0 ≤ K * (2 * I)^2 * s.dq x * s.V x by positivity)]

/-- Moving endpoints are permitted. At the crossing, a fixed
V₀(A₀−V₀) = c₀ determines the limiting normalized radius. -/
theorem normalized_radius {T : ℕ → ℝ} {y V A t g : ℕ → ℝ → ℝ}
    {c₀ : ℝ} (hc : 0 < c₀)
    (hgeo : ∀ᶠ n in atTop, Geometry (T n) (y n) (V n) (A n) (t n))
    (hfix : ∀ᶠ n in atTop, V n 0 * (A n 0 - V n 0) = c₀)
    (hbudget : ∀ᶠ n in atTop, Budget (T n) (V n) (t n) (g n))
    (hsmall : Tendsto (fun n => g n (T n) - g n 0) atTop (𝓝 0)) :
    Tendsto (fun n => y n 0) atTop (𝓝 (1/c₀)) := by
  have hz : Tendsto (fun n => logScale (y n) (V n) (A n) 0) atTop (𝓝 0) := by
    have hl := hsmall.neg
    rw [neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hgeo,hbudget] with n he hb
      exact (he.scale hb (left_mem_Icc.mpr he.time)).1
    · filter_upwards [hgeo,hbudget] with n he hb
      exact (he.scale hb (left_mem_Icc.mpr he.time)).2
  have hh := hz.rexp.div_const c₀
  rw [Real.exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hgeo,hfix] with n he hf
  have hp := (he.positive 0 (left_mem_Icc.mpr he.time)).1
  simp only [logScale,hf,Real.exp_log (mul_pos hp hc),mul_div_cancel_right₀ _ hc.ne']


theorem Minimizing.radius {s : ℕ → Tail} {K δ I c₀ : ℝ}
    (h : Minimizing s K δ I) (hc : 0 < c₀) {y A : ℕ → ℝ → ℝ}
    (hgeo : ∀ᶠ n in atTop, Geometry (s n).stop (y n) (s n).V (A n) (s n).t)
    (hfix : ∀ᶠ n in atTop, (s n).V 0 * (A n 0 - (s n).V 0) = c₀) :
    Tendsto (fun n => y n 0) atTop (𝓝 (1/c₀)) := by
  let L := 20 * K * (2 * I)^2
  have hb : ∀ᶠ n in atTop, Budget (s n).stop (s n).V (s n).t
      (fun x => L * (s n).q x) := by
    filter_upwards [h.estimates,h.reciprocal_lower] with n he hs
    exact he.budget h.positive hs
  refine normalized_radius hc hgeo hfix hb ?_
  have hu := h.excess.const_mul L
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.estimates] with n he
    have hk := he.pos
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (he.mono (left_mem_Icc.mpr he.time) (right_mem_Icc.mpr he.time) he.time)
      (by unfold L; positivity))
  · filter_upwards [h.estimates] with n he
    have hk := he.pos
    have hl : 0 ≤ L := by unfold L; positivity
    linarith only [mul_le_mul_of_nonneg_left he.base hl]

end KerrGaps.Rigidity
