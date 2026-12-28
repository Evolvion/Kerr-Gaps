import KerrGaps.RigiditySphere

/-!
# From a small observed spin gap to normalized mass rigidity

No convergence of the other observables is used in this argument.
The weak exterior normalization estimate only needs c²i ≤ 1 and
H ≥ 1/3, which give iV² ≤ 9. The more precise reciprocal bound in
RigidityTail is used later for the observed quadrupoles.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

theorem weak_inertia {V H i : ℝ} (hi : 0 ≤ i) (hh : 1/3 ≤ H)
    (hu : (H*V)^2*i ≤ 1) : i * V^2 ≤ 9 := by
  have hh' := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/3 by norm_num) hh 2
  linarith only [hu,mul_le_mul_of_nonneg_right hh' (mul_nonneg hi (sq_nonneg V))]

/-- At the normalized crossing the level is affine in the matched
excess. The multiplier includes the constant used to rescale the gap. -/
structure SpinSequence (s : ℕ → Tail) (e : ℕ → ℝ → ℝ) (K δ : ℝ) : Prop where
  estimates : ∀ᶠ n in atTop, (s n).Estimates K δ
  spin : Tendsto (fun n => 1 + (s n).q (s n).stop) atTop (𝓝 (1 + δ))
  ceiling : ∀ᶠ n in atTop, ∀ x ∈ Ico 0 (s n).stop, (s n).i x * (s n).V x ^ 2 ≤ 9
  multiplier : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∃ c ∈ Icc 0 C, e n 0 = c * ((s n).q 0 - δ)

namespace SpinSequence

variable {s : ℕ → Tail} {e : ℕ → ℝ → ℝ} {K δ : ℝ}

theorem excess (h : SpinSequence s e K δ) :
    Tendsto (fun n => (s n).q (s n).stop - δ) atTop (𝓝 0) := by
  simpa only [add_sub_add_left_eq_sub, sub_self] using
    h.spin.sub (tendsto_const_nhds (x := 1 + δ))

/-- The gap of the normalized comparison level vanishes at the
crossing. Only positivity and an upper bound on its multiplier enter. -/
theorem crossing (h : SpinSequence s e K δ) :
    Tendsto (fun n => e n 0) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h.multiplier
  have hu := h.excess.const_mul C
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.estimates,hc] with n he hn
    obtain ⟨c,hl,hh⟩ := hn
    rw [hh]
    exact mul_nonneg hl.1 (sub_nonneg.mpr he.base)
  · filter_upwards [h.estimates,hc] with n he hn
    obtain ⟨c,hl,hh⟩ := hn
    have hm := he.mono (left_mem_Icc.mpr he.time) (right_mem_Icc.mpr he.time) he.time
    rw [hh]
    exact mul_le_mul hl.2 (by linarith only [hm]) (sub_nonneg.mpr he.base) hC

theorem budget (h : SpinSequence s e K δ) :
    ∀ᶠ n in atTop, Budget (s n).stop (s n).V (s n).t (fun x => 432*K*(s n).q x) := by
  filter_upwards [h.estimates,h.ceiling] with n he hn
  refine ⟨continuousOn_const.mul he.cq,?_⟩
  intro x hx
  obtain ⟨hv,hu,_,_⟩ := he.geometry x hx
  have hp := he.ip x (Ico_subset_Icc_self hx)
  have hk := he.pos
  have hd := he.dq_nonneg hx
  have hb := pow_le_pow_left₀ (show 0 ≤ (s n).i x * (s n).V x ^ 2 by positivity)
    (hn x hx) 2
  have h₂ : (s n).V x ^ 2 ≤ 4/3*(s n).V x := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ K * (s n).dq x * (s n).V x ^ 2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ K * (s n).dq x by positivity)
  refine ⟨_,(he.derivQ x hx).const_mul _, (defect_le hv).trans ?_⟩
  apply (div_le_iff₀ hv).mpr
  linarith only [he.spin x hx,h₃,h₄]

theorem radius (h : SpinSequence s e K δ) {c₀ : ℝ} (hc : 0 < c₀)
    {y A : ℕ → ℝ → ℝ}
    (hgeo : ∀ᶠ n in atTop, Geometry (s n).stop (y n) (s n).V (A n) (s n).t)
    (hfix : ∀ᶠ n in atTop, (s n).V 0 * (A n 0 - (s n).V 0) = c₀) :
    Tendsto (fun n => y n 0) atTop (𝓝 (1/c₀)) := by
  refine normalized_radius hc hgeo hfix h.budget ?_
  have hu := h.excess.const_mul (432*K)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.estimates] with n he
    have hk := he.pos
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (he.mono (left_mem_Icc.mpr he.time) (right_mem_Icc.mpr he.time) he.time)
      (by positivity))
  · filter_upwards [h.estimates] with n he
    have hk := he.pos
    linarith only [mul_le_mul_of_nonneg_left he.base (show 0 ≤ 432*K by positivity)]

/-- Class B profile rigidity driven by the spin coefficient. The inputs
are the normalized reference and stellar differential estimates, the
affine crossing level, the definition of the enclosed mass, and monotonicity.
The theorem supplies the convergence of the metric, radii and mass without
any assumed convergence of the other responses. -/
theorem profile (h : SpinSequence s e K δ)
    {A y H m : ℕ → ℝ → ℝ} {R Y : ℝ → ℝ} {D u c₀ : ℝ}
    (ref : SphereArc R Y u) (hc : 0 < c₀) (hY : Y 0 = 1/c₀)
    (hgeo : ∀ᶠ n in atTop, Geometry (s n).stop (y n) (s n).V (A n) (s n).t)
    (hfix : ∀ᶠ n in atTop, (s n).V 0 * (A n 0 - (s n).V 0) = c₀)
    (p : ∀ᶠ n in atTop, Passage (A n) (s n).t (e n) (H n) R D)
    (hy : ∀ᶠ n in atTop, Radius (A n) (H n) (y n))
    (hmono : ∀ᶠ n in atTop, Monotone (m n))
    (hbound : ∀ᶠ n in atTop, ∀ r, m n r ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ≤ 0, ∀ᶠ n in atTop, m n (y n x) = fraction (y n x) (H n x)) :
    TendstoUniformly m sphere atTop := by
  have hzero := h.radius hc hgeo hfix
  rw [← hY] at hzero
  exact ref.profile p h.crossing hy hzero hmono hbound hm

end SpinSequence
end KerrGaps.Rigidity
