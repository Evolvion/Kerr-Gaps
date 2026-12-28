import KerrGaps.RigidityProfile
import KerrGaps.Comparison
import Mathlib.Analysis.Real.Sqrt

/-!
# Geometry to the past of the normalized crossing in class B

For the uniform-sphere comparison s(A)=min(V,(A+1)/2). Its induced A
equation is globally Lipschitz, even though V itself is singular at 1.
The envelope e + |A−R| uses the spin gap e multiplied by a fixed positive
constant so that its forcing dominates 4(s−t). A lower bound for the
right slopes gives a backward estimate without any bound on the number
of crossings of the join.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- The ceiling for t on the class B reference. -/
def control (a : ℝ) : ℝ := min (Real.sqrt (a^2-1)) ((a+1)/2)

/-- The normalized metric h on that reference. -/
def metric (a : ℝ) : ℝ := a - control a

/-- Radial velocity on the upper ceiling for t. -/
def drift (a : ℝ) : ℝ := (a^2-1-2*(control a)^2)/a

theorem control_bounds {a : ℝ} (ha : 1 ≤ a) : 0 ≤ control a ∧ control a ≤ a := by
  unfold control
  exact ⟨le_min (Real.sqrt_nonneg _) (by linarith),
    (min_le_right _ _).trans (by linarith)⟩

theorem drift_eq {a : ℝ} (ha : 1 ≤ a) :
    drift a = max (1 / a - a) (a/2 - 1 - 3/(2*a)) := by
  have hp : 0 < a := by linarith
  have hv := Real.sq_sqrt (show 0 ≤ a^2-1 by nlinarith)
  have hs : 0 ≤ (a+1)/2 := by positivity
  unfold drift control
  rcases le_total (Real.sqrt (a^2-1)) ((a+1)/2) with h | h
  · have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [min_eq_left h,hv,max_eq_left]
    · field_simp
      ring
    · field_simp
      linarith only [hq,hv]
  · have hq := pow_le_pow_left₀ hs h 2
    rw [min_eq_right h,max_eq_right]
    · field_simp
      ring
    · field_simp
      linarith only [hq,hv]

private theorem drift_sub {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    drift a - drift b ≤ 2 * |a-b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
  have hi : |1/a - 1/b| ≤ |a-b| := by
    rw [show 1/a - 1/b = -(a-b)/(a*b) by field_simp; ring, abs_div, abs_neg,
      abs_of_pos (mul_pos ha' hb')]
    exact div_le_self (abs_nonneg _) hab
  have hd : 3/(2*a) - 3/(2*b) = 3/2 * (1/a - 1/b) := by field_simp
  rw [drift_eq ha,drift_eq hb,sub_le_iff_le_add]
  apply max_le
  · have h := le_max_left (1/b - b) (b/2 - 1 - 3/(2*b))
    linarith only [h,(abs_le.mp hi).2,(abs_le.mp (le_refl |a-b|)).1]
  · have h := le_max_right (1/b - b) (b/2 - 1 - 3/(2*b))
    linarith only [h,hd,(abs_le.mp hi).1,le_abs_self (a-b)]

theorem drift_lipschitz {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |drift a - drift b| ≤ 2 * |a-b| := by
  have hh := drift_sub hb ha
  rw [abs_sub_comm b a] at hh
  exact abs_le.mpr ⟨by linarith only [hh],drift_sub ha hb⟩

/-- The actual velocity differs from the reference field at a by a
nonnegative term bounded by 4(s−t). -/
theorem drift_error {a b t : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : 0 ≤ t) (hu : t ≤ control a) :
    |(a^2-1-2*t^2)/a - drift b| ≤ 4 * (control a - t) + 2 * |a-b| := by
  have hp : 0 < a := by linarith
  have hc := (control_bounds ha).2
  have hd : |(a^2-1-2*t^2)/a - drift a| ≤ 4 * (control a - t) := by
    unfold drift
    rw [← sub_div,abs_of_nonneg]
    · apply (div_le_iff₀ hp).mpr
      linarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ 2*a - (control a + t) by linarith only [hc,hu])]
    · apply div_nonneg _ hp.le
      linarith only [pow_le_pow_left₀ ht hu 2]
  exact (abs_sub_le _ (drift a) _).trans (add_le_add hd (drift_lipschitz ha hb))

/-- A differentiable lower support gives the needed one-sided bound on
the slopes of a continuous envelope, including at a corner. -/
theorem supporting_slope {f g : ℝ → ℝ} {x d r : ℝ}
    (hd : HasDerivWithinAt f d (Ici x) x) (he : f x = g x)
    (hle : ∀ z, f z ≤ g z) (hr : r < d) :
    ∃ᶠ z in 𝓝[>] x, r < slope g x z := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  apply Eventually.frequently
  filter_upwards [ht.eventually_const_lt hr,self_mem_nhdsWithin] with z hz hx
  rw [slope_def_field] at hz ⊢
  rw [he] at hz
  exact hz.trans_le (div_le_div_of_nonneg_right
    (sub_le_sub (hle z) le_rfl) (sub_nonneg.mpr (le_of_lt hx)))

theorem envelope_slope {e w : ℝ → ℝ} {x de dw r : ℝ}
    (he : HasDerivWithinAt e de (Ici x) x) (hw : HasDerivWithinAt w dw (Ici x) x)
    (hr : r < de - |dw|) :
    ∃ᶠ z in 𝓝[>] x, r < slope (fun u => e u + |w u|) x z := by
  rcases le_total 0 (w x) with h | h
  · exact supporting_slope (he.fun_add hw) (by simp [abs_of_nonneg h])
      (fun z => add_le_add le_rfl (le_abs_self (w z)))
      (by linarith only [hr,neg_le_abs dw])
  · exact supporting_slope (he.fun_sub hw) (by simp [abs_of_nonpos h, sub_eq_add_neg])
      (fun z => by linarith only [neg_le_abs (w z)]) (by linarith only [hr,le_abs_self dw])

/-- The normalized spin gap e is 4/c times the raw gap when the raw
source is at least c(s−t). The reference trajectory is R. -/
structure Interior (A t e R : ℝ → ℝ) (K : ℝ) : Prop where
  damping : 2 ≤ K
  cross : A 0 = R 0
  ca : ContinuousOn A (Iic 0)
  cr : ContinuousOn R (Iic 0)
  ce : ContinuousOn e (Iic 0)
  domain : ∀ x ≤ 0, 1 ≤ A x ∧ 1 ≤ R x ∧ 0 ≤ e x
  matter : ∀ x < 0, 0 ≤ t x ∧ t x ≤ control (A x)
  da : ∀ x < 0, HasDerivWithinAt A ((A x ^ 2 - 1 - 2 * t x ^ 2) / A x) (Ici x) x
  dr : ∀ x < 0, HasDerivWithinAt R (drift (R x)) (Ici x) x
  forcing : ∀ x < 0, ∃ d, HasDerivWithinAt e d (Ici x) x ∧
    4 * (control (A x) - t x) ≤ d + K * e x

namespace Interior

variable {A t e R : ℝ → ℝ} {K : ℝ}

theorem backward (h : Interior A t e R K) {x : ℝ} (hx : x ≤ 0) :
    (e x + |A x - R x|) * Real.exp ((-K - 1) * (0 - x)) ≤ e 0 := by
  let G := fun z => e z + |A z - R z|
  have hc : ContinuousOn G (Icc x 0) :=
    (h.ce.add (h.ca.sub h.cr).abs).mono Icc_subset_Iic_self
  have hg : G 0 = e 0 := by simp [G,h.cross]
  by_cases hp : 0 < G x
  · rw [← hg]
    refine Comparison.annulus_slope (de := fun z => -K * G z)
      hc ?_ (fun _ _ _ => le_rfl) hp (right_mem_Icc.mpr hx)
    intro z hz r hr
    obtain ⟨a,b,c⟩ := h.domain z hz.2.le
    obtain ⟨ht,hu⟩ := h.matter z hz.2
    obtain ⟨d,hd,hs⟩ := h.forcing z hz.2
    apply envelope_slope hd ((h.da z hz.2).fun_sub (h.dr z hz.2))
    unfold G at hr
    linarith only [hr,hs,drift_error a b ht hu,
      mul_le_mul_of_nonneg_right h.damping (abs_nonneg (A z - R z))]
  · have hle : G x ≤ 0 := le_of_not_gt hp
    exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans (h.domain 0 le_rfl).2.2

theorem compact (h : Interior A t e R K) {a x : ℝ} (hx : x ∈ Icc a 0) :
    e x + |A x - R x| ≤ e 0 * Real.exp ((K + 1) * (-a)) := by
  have hm : (-K - 1) * (0 - a) ≤ (-K - 1) * (0 - x) :=
    mul_le_mul_of_nonpos_left (by linarith only [hx.1]) (by linarith only [h.damping])
  have hp := add_nonneg (h.domain x hx.2).2.2 (abs_nonneg (A x - R x))
  have hl := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) hp).trans (h.backward hx.2)
  rw [show (-K - 1) * (0 - a) = -((K+1)*(-a)) by ring,Real.exp_neg,← div_eq_mul_inv] at hl
  exact (div_le_iff₀ (Real.exp_pos _)).mp hl

/-- Uniform convergence of the metric variable and vanishing of the
normalized gap on each fixed backward interval. -/
theorem convergence {A t e : ℕ → ℝ → ℝ}
    (h : ∀ᶠ n in atTop, Interior (A n) (t n) (e n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) (a : ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a 0, e n x + |A n x - R x| < ε := by
  intro ε hε
  have hz := he.mul_const (Real.exp ((K + 1) * (-a)))
  rw [zero_mul] at hz
  filter_upwards [h,hz.eventually_lt_const hε] with n hn hu
  exact fun _ hx => (hn.compact hx).trans_lt hu

end Interior
end KerrGaps.Rigidity
