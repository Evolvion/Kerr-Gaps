import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Comparison on an annulus and at a singular endpoint

Right derivatives suffice. The coefficient in a linear gap equation only
needs a lower bound while the gap is positive. For the reversed comparison
on a ceiling we need no upper bound on the singular coefficient.
-/

namespace KerrGaps.Comparison

open Set Filter
open scoped Topology

variable {a b m : ℝ} {e de : ℝ → ℝ}

/-- The exponential with slightly smaller rate is a strict lower barrier. -/
theorem annulus_slope (hc : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∀ r < de x, ∃ᶠ z in 𝓝[>] x, r < slope e x z)
    (hr : ∀ x ∈ Ico a b, 0 < e x → m * e x ≤ de x)
    (ha : 0 < e a) {x : ℝ} (hx : x ∈ Icc a b) :
    e a * Real.exp ((m - 1) * (x - a)) ≤ e x := by
  let B := fun y : ℝ => -(e a * Real.exp ((m - 1) * (y - a)))
  have dB (y : ℝ) : HasDerivAt B ((m - 1) * B y) y := by
    have d := (((((hasDerivAt_id' y).sub_const a).const_mul (m-1)).exp).const_mul (e a)).neg
    convert d using 1
    unfold B
    ring
  have he : -e a ≤ B a := by simp [B]
  have hcmp (y : ℝ) (hy : y ∈ Ico a b) (heq : -e y = B y) :
      -de y < (m - 1) * B y := by
    have ey : 0 < e y := by
      rw [neg_inj.mp heq]
      exact mul_pos ha (Real.exp_pos _)
    rw [← heq]
    linarith only [ey, hr y hy ey]
  have hr' (y : ℝ) (hy : y ∈ Ico a b) (r : ℝ) (hle : -de y < r) :
      ∃ᶠ z in 𝓝[>] y, slope (-e) y z < r := by
    refine (hd y hy (-r) (by linarith)).mono ?_
    intro z hz
    change slope (fun u => -e u) y z < r
    rw [slope_neg]
    linarith only [hz]
  exact neg_le_neg_iff.mp
    (image_le_of_liminf_slope_right_lt_deriv_boundary
      (f' := fun y => -de y) hc.neg hr' he dB hcmp hx)

/-- The right derivative version on an ordinary interval. -/
theorem annulus (hc : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt e (de x) (Ici x) x)
    (hr : ∀ x ∈ Ico a b, 0 < e x → m * e x ≤ de x)
    (ha : 0 < e a) {x : ℝ} (hx : x ∈ Icc a b) :
    e a * Real.exp ((m - 1) * (x - a)) ≤ e x := by
  refine annulus_slope hc ?_ hr ha hx
  intro y hy r h
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show y ∉ Ioi y by simp)).mp
    ((hd y hy).mono Ioi_subset_Ici_self)
  exact (ht.eventually_const_lt h).frequently

/-- Nonnegative forcing and a continuous linear coefficient preserve strict separation. -/
theorem positive {k r : ℝ → ℝ}
    (hc : ContinuousOn e (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt e (k x * e x + r x) (Ici x) x)
    (hr : ∀ x ∈ Ico a b, 0 ≤ r x) (ha : 0 < e a)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 < e x := by
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hk
  have bound (y : ℝ) (hy : y ∈ Ico a b) (h : 0 < e y) : k z * e y ≤ k y * e y + r y :=
    le_trans (mul_le_mul_of_nonneg_right (hz (Ico_subset_Icc_self hy)) h.le)
      (le_add_of_nonneg_right (hr y hy))
  exact (mul_pos ha (Real.exp_pos _)).trans_le
    (annulus (de := fun y => k y * e y + r y) hc hd bound ha hx)

/-- A negative right derivative produces a strictly lower value before b. -/
theorem falls {x d : ℝ} (hx : x < b)
    (hd : HasDerivWithinAt e d (Ici x) x) (hn : d < 0) :
    ∃ y ∈ Ioo x b, e y < e x := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  obtain ⟨y, hy, hs⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b from Ioo_mem_nhdsGT hx).and
    (hlim.eventually_lt_const hn)).exists
  rw [slope_def_field] at hs
  have h := (div_lt_iff₀ (sub_pos.mpr hy.1)).mp hs
  rw [zero_mul] at h
  exact ⟨y, hy, sub_neg.mp h⟩

/-- At the incoming endpoint b the gap is allowed to be zero. No derivative
there is required, so infinite coefficients at that endpoint are harmless. -/
theorem positive_before (hab : a < b) (hc : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt e (de x) (Ici x) x)
    (hr : ∀ x ∈ Ico a b, e x ≤ 0 → de x < 0) (hb : 0 ≤ e b) : 0 < e a := by
  by_contra! ha
  have ha' : a ∈ Ico a b := left_mem_Ico.mpr hab
  obtain ⟨y, hy, hey⟩ := falls hab (hd a ha') (hr a ha' ha)
  have hc' := hc.mono (Icc_subset_Icc_left hy.1.le)
  have hcmp (z : ℝ) (hz : z ∈ Ico y b) (heq : e z = e y) : de z < 0 :=
    hr z ⟨hy.1.le.trans hz.1, hz.2⟩ (heq.le.trans (hey.le.trans ha))
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f' := de) (B := fun _ => e y) (B' := fun _ => 0) hc' (fun z hz => hd z ⟨hy.1.le.trans hz.1, hz.2⟩)
    le_rfl (fun z => hasDerivAt_const z (e y)) hcmp (right_mem_Icc.mpr hy.2.le)
  exact (hey.trans_le ha).not_ge (hb.trans h)

/-- A strict source and nonpositive damping keep a vanishing central trace
nonnegative, even though its sign is unknown at finite past times. -/
theorem center_nonneg (hc : ContinuousOn e (Iic b))
    (hd : ∀ x < b, HasDerivWithinAt e (de x) (Ici x) x)
    (hr : ∀ x < b, e x ≤ 0 → 0 < de x)
    (hz : Tendsto e atBot (𝓝 0)) : 0 ≤ e b := by
  by_contra! h
  obtain ⟨y, hy, he⟩ :=
    ((eventually_lt_atBot b).and (hz.eventually_const_lt (show e b / 2 < 0 by linarith))).exists
  have cmp (x : ℝ) (hx : x ∈ Ico y b) (heq : -e x = -(e b / 2)) : -de x < 0 := by
    exact neg_neg_of_pos (hr x hx.2 (by linarith))
  have sub := hc.mono (Icc_subset_Iic_self (a := y))
  have hb : -e b ≤ -(e b/2) := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun x => -de x) (B := fun _ => -(e b / 2)) (B' := fun _ => 0)
    sub.neg (fun x hx => (hd x hx.2).neg) (neg_le_neg he.le)
    (fun x => hasDerivAt_const x (-(e b / 2))) cmp (right_mem_Icc.mpr hy.le)
  linarith

/-- A vanishing center value is sufficient even with no positive seed.
The damping need only be nonpositive and the source strictly positive
on an early interval. On the remaining annulus, the source may vanish. -/
theorem from_center {k r : ℝ → ℝ} (hc : ContinuousOn e (Iic b))
    (hk : ContinuousOn k (Iic b))
    (hd : ∀ x < b, HasDerivWithinAt e (k x * e x + r x) (Ici x) x)
    (hz : Tendsto e atBot (𝓝 0))
    (hp : ∀ᶠ x in atBot, k x ≤ 0 ∧ 0 < r x)
    (hr : ∀ x < b, 0 ≤ r x) : 0 < e b := by
  obtain ⟨c, hprev⟩ := eventually_atBot.mp hp
  obtain ⟨y, hy, hyc⟩ := ((eventually_lt_atBot b).and (eventually_le_atBot c)).exists
  have he : 0 ≤ e y := by
    refine center_nonneg (de := fun x => k x * e x + r x)
      (hc.mono (Iic_subset_Iic.mpr hy.le)) (fun x hx => hd x (hx.trans hy)) ?_ hz
    intro x hx hex
    have h := hprev x (hx.le.trans hyc)
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos h.1 hex) h.2
  obtain ⟨a, ha, hseed⟩ : ∃ a ≤ b, 0 < e a := by
    rcases he.eq_or_lt with heq | hpos
    · have hrate : -(k y * e y + r y) < 0 := by
        rw [← heq, mul_zero, zero_add]
        exact neg_neg_of_pos (hprev y hyc).2
      obtain ⟨z, hz', hlt⟩ := falls hy (hd y hy).neg hrate
      exact ⟨z, hz'.2.le, heq.trans_lt (neg_lt_neg_iff.mp hlt)⟩
    · exact ⟨y, hy.le, hpos⟩
  exact positive (r := r) (hc.mono Icc_subset_Iic_self) (hk.mono Icc_subset_Iic_self)
    (fun x hx => hd x hx.2) (fun x hx => hr x hx.2) hseed (right_mem_Icc.mpr ha)

end KerrGaps.Comparison
