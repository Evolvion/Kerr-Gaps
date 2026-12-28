import KerrGaps.RigiditySpin

/-!
# Selection of a bounded solution from the infinite past

On every fixed compact subinterval the forcing can be made small late
in the sequence. A uniform bound on the solutions in the past and a
positive lower damping rate then suffice. The proof uses a linear
barrier of increasing height towards the past.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

section Damping

variable {w k r : ℝ → ℝ} {a κ ε : ℝ}

/-- The line ε/2 − κεx/4 is a strict upper barrier whenever the forcing
has magnitude less than κε/4. -/
theorem descending_line (ha : a ≤ 0) (hk : 0 < κ) (he : 0 < ε)
    (hc : ContinuousOn w (Icc a 0))
    (hd : ∀ x ∈ Ico a 0, HasDerivWithinAt w (-k x * w x + r x) (Ici x) x)
    (hk' : ∀ x ∈ Ico a 0, κ ≤ k x)
    (hr : ∀ x ∈ Ico a 0, r x < κ * ε/4)
    (hstart : w a ≤ ε/2 - κ * ε/4 * a) :
    w 0 ≤ ε/2 := by
  let B := fun x => ε/2 - κ * ε/4 * x
  have db (x : ℝ) : HasDerivAt B (-(κ * ε/4)) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (κ * ε/4)).const_sub (ε/2))
  have cmp (x : ℝ) (hx : x ∈ Ico a 0) (heq : w x = B x) :
      -k x * w x + r x < -(κ * ε/4) := by
    have hw : ε/2 ≤ w x := by
      rw [heq]
      unfold B
      linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ κ * ε/4 by positivity) hx.2.le]
    have hm := mul_le_mul (hk' x hx) hw (by positivity) (hk.le.trans (hk' x hx))
    linarith only [hm,hr x hx]
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun x => -k x * w x + r x) (B := B) (B' := fun _ => -(κ * ε/4))
    hc hd hstart db cmp (right_mem_Icc.mpr ha)
  simpa only [B,mul_zero,sub_zero] using h

theorem damped (ha : a ≤ 0) (hk : 0 < κ) (he : 0 < ε)
    (hc : ContinuousOn w (Icc a 0))
    (hd : ∀ x ∈ Ico a 0, HasDerivWithinAt w (-k x * w x + r x) (Ici x) x)
    (hk' : ∀ x ∈ Ico a 0, κ ≤ k x)
    (hr : ∀ x ∈ Ico a 0, |r x| < κ * ε/4)
    (hstart : |w a| ≤ ε/2 - κ * ε/4 * a) :
    |w 0| < ε := by
  have hp := descending_line ha hk he hc hd hk'
    (fun x hx => (le_abs_self _).trans_lt (hr x hx)) ((le_abs_self _).trans hstart)
  have hn := descending_line (w := -w) (r := -r) ha hk he hc.neg
    (by
      intro x hx
      convert (hd x hx).neg using 1
      simp only [Pi.neg_apply]
      ring)
    hk' (fun x hx => (neg_le_abs _).trans_lt (hr x hx)) ((neg_le_abs _).trans hstart)
  change -w 0 ≤ ε/2 at hn
  exact abs_lt.mpr ⟨by linarith only [hn,he],by linarith only [hp,he]⟩

end Damping

/-- Bounded past values with uniform damping and locally vanishing
forcing select the reference value at the crossing. -/
theorem damped_limit {w k r : ℕ → ℝ → ℝ} {κ D : ℝ}
    (hk : 0 < κ) (hD : 0 ≤ D)
    (hc : ∀ᶠ n in atTop, ContinuousOn (w n) (Iic 0))
    (hb : ∀ᶠ n in atTop, ∀ x ≤ 0, |w n x| ≤ D)
    (hd : ∀ᶠ n in atTop, ∀ x < 0,
      HasDerivWithinAt (w n) (-k n x * w n x + r n x) (Ici x) x ∧ κ ≤ k n x)
    (hr : ∀ a ≤ 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ico a 0, |r n x| < ε) :
    Tendsto (fun n => w n 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := -(D / (κ * ε/4))
  have ha : a ≤ 0 := neg_nonpos.mpr (by positivity)
  have heq : κ * ε/4 * a = -D := by
    unfold a
    rw [mul_neg,mul_div_cancel₀ _ (show κ * ε/4 ≠ 0 by positivity)]
  filter_upwards [hc,hb,hd,hr a ha (κ * ε/4) (by positivity)] with n hn hm hl hh
  rw [Real.dist_eq,sub_zero]
  exact damped ha hk hε (hn.mono Icc_subset_Iic_self)
    (fun _ hx => (hl _ hx.2).1) (fun _ hx => (hl _ hx.2).2) hh
    (by linarith only [hm a ha,heq,hε])

end KerrGaps.Rigidity
