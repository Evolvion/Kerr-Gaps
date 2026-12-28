import KerrGaps.RigidityTail

/-!
# Endpoint rigidity of the three quadrupolar tides and inertia

The geometry on compact intervals determines the crossing data. These
theorems propagate convergence from that crossing to the observed values
in vacuum. Neither the duration of a tail nor its endpoint radius needs
a uniform bound.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- A spin minimizing sequence with the Section VI rate estimates.
Convergence at time zero is an interior, normalized-crossing input. -/
structure Minimizing (s : ℕ → Tail) (K δ I : ℝ) : Prop where
  positive : 0 < I
  estimates : ∀ᶠ n in atTop, (s n).Estimates K δ
  spin : Tendsto (fun n => 1 + (s n).q (s n).stop) atTop (𝓝 (1 + δ))
  initial : Tendsto (fun n => (s n).i 0) atTop (𝓝 I)

namespace Minimizing

variable {s : ℕ → Tail} {K δ I : ℝ}

/-- The available spin excess vanishes. -/
theorem excess (h : Minimizing s K δ I) :
    Tendsto (fun n => (s n).q (s n).stop - δ) atTop (𝓝 0) := by
  simpa only [add_sub_add_left_eq_sub, sub_self] using
    h.spin.sub (tendsto_const_nhds (x := 1 + δ))

theorem reciprocal_limit (h : Minimizing s K δ I) :
    Tendsto (fun n => (s n).floorI K δ) atTop (𝓝 I⁻¹) := by
  simpa only [Tail.floorI, mul_zero, sub_zero] using
    (h.initial.inv₀ h.positive.ne').sub (h.excess.const_mul (K^2))

/-- The factor two holds eventually, independently of the duration. -/
theorem reciprocal_lower (h : Minimizing s K δ I) :
    ∀ᶠ n in atTop, (2 * I)⁻¹ ≤ (s n).floorI K δ := by
  have hi := h.positive
  have ht : (2 * I)⁻¹ < I⁻¹ := (inv_lt_inv₀ (by positivity) hi).mpr (by linarith)
  exact (h.reciprocal_limit.eventually_const_lt ht).mono (fun _ hx => hx.le)

theorem uniformly_bounded (h : Minimizing s K δ I) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (s n).stop, (s n).i x ≤ 2 * I := by
  filter_upwards [h.estimates,h.reciprocal_lower] with n he hs
  exact fun _ hx => he.bounded h.positive hs hx

/-- Convergence of the total normalized cost, expressed through any
primitive. No estimate for its endpoint increment is assumed. -/
theorem cumulative (h : Minimizing s K δ I) {F : ℕ → ℝ → ℝ}
    (hc : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc 0 (s n).stop) ∧
      ∀ x ∈ Ico 0 (s n).stop, HasDerivWithinAt (F n)
        (((s n).V x - (s n).t x) / (s n).V x ^ 6) (Ici x) x) :
    Tendsto (fun n => F n (s n).stop - F n 0) atTop (𝓝 0) := by
  have hu := h.excess.const_mul (K * (2 * I)^2)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hc,h.estimates] with n hf he
    have hm := ordered hf.1 (by
      intro x hx
      obtain ⟨hv,_,_,ht⟩ := he.geometry x hx
      exact ⟨_,hf.2 x hx,div_nonneg (sub_nonneg.mpr ht) (pow_nonneg hv.le _)⟩)
    exact sub_nonneg.mpr (hm (left_mem_Icc.mpr he.time) (right_mem_Icc.mpr he.time) he.time)
  · filter_upwards [hc,h.estimates,h.reciprocal_lower] with n hf he hs
    exact he.cumulative h.positive hs hf.1 hf.2

/-- Convergence is uniform along all late tails, even for estimates valid
only while the response stays in a fixed open neighborhood of c. -/
theorem uniform_response (h : Minimizing s K δ I)
    {f : ℕ → ℝ → ℝ} {c r C : ℝ} {p : ℕ} (hr : 0 < r) (hC : 0 ≤ C)
    (hp : p ≤ 6) (hinit : Tendsto (fun n => f n 0) atTop (𝓝 c))
    (hrate : ∀ᶠ n in atTop, (s n).LocalRate (f n) c r C p) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (s n).stop, |f n x - c| < ε := by
  intro ε hε
  have hz : Tendsto (fun n =>
      6 * C * K * (2 * I)^2 * ((s n).q (s n).stop - δ) + |f n 0 - c|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,zero_add] using
      (h.excess.const_mul (6 * C * K * (2 * I)^2)).add
        (hinit.sub (tendsto_const_nhds (x := c))).abs
  filter_upwards [h.estimates, h.reciprocal_lower, hrate,
    hz.eventually_lt_const hr, hz.eventually_lt_const hε] with n he hs hl hsmall hle
  exact fun x hx => (he.response h.positive hs hC hp hl hsmall x hx).trans_lt hle

theorem response (h : Minimizing s K δ I)
    {f : ℕ → ℝ → ℝ} {c r C : ℝ} {p : ℕ} (hr : 0 < r) (hC : 0 ≤ C)
    (hp : p ≤ 6) (hinit : Tendsto (fun n => f n 0) atTop (𝓝 c))
    (hrate : ∀ᶠ n in atTop, (s n).LocalRate (f n) c r C p) :
    Tendsto (fun n => f n (s n).stop) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.estimates,h.uniform_response hr hC hp hinit hrate ε hε] with n he hb
  rw [Real.dist_eq]
  exact hb _ (right_mem_Icc.mpr he.time)

/-- The absolute inertia estimate makes inertia itself a response.
No lower bound by the limiting inertia is needed. -/
theorem inertia (h : Minimizing s K δ I) :
    Tendsto (fun n => (s n).i (s n).stop) atTop (𝓝 I) := by
  obtain ⟨j,hj⟩ := h.estimates.exists
  refine h.response (f := fun n => (s n).i) (p := 6) (by norm_num : (0:ℝ) < 1)
    hj.pos.le le_rfl h.initial ?_
  filter_upwards [h.estimates] with n he
  exact ⟨he.ci,fun x hx _ => ⟨_,he.derivI x hx,he.inertia x hx⟩⟩

/-- Simultaneous endpoint convergence in class B. L is the electric
quadrupolar deformability Λ₂. P and M are the two magnetic coefficients
S₂,₊ and S₂,₋, with no change of sign needed in the absolute rate bounds.
A common radius and constant may be chosen by taking the minimum and
maximum, respectively, over the three local estimates. -/
theorem i_love_q_magnetic (h : Minimizing s K δ I)
    {L P M : ℕ → ℝ → ℝ} {l₀ p₀ m₀ r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hL : Tendsto (fun n => L n 0) atTop (𝓝 l₀))
    (hP : Tendsto (fun n => P n 0) atTop (𝓝 p₀))
    (hM : Tendsto (fun n => M n 0) atTop (𝓝 m₀))
    (dL : ∀ᶠ n in atTop, (s n).LocalRate (L n) l₀ r C 6)
    (dP : ∀ᶠ n in atTop, (s n).LocalRate (P n) p₀ r C 5)
    (dM : ∀ᶠ n in atTop, (s n).LocalRate (M n) m₀ r C 5) :
    Tendsto (fun n => (s n).i (s n).stop) atTop (𝓝 I) ∧
    Tendsto (fun n => L n (s n).stop) atTop (𝓝 l₀) ∧
    Tendsto (fun n => P n (s n).stop) atTop (𝓝 p₀) ∧
    Tendsto (fun n => M n (s n).stop) atTop (𝓝 m₀) :=
  ⟨h.inertia, h.response hr hC le_rfl hL dL,
    h.response hr hC (by decide) hP dP, h.response hr hC (by decide) hM dM⟩

end Minimizing
end KerrGaps.Rigidity
