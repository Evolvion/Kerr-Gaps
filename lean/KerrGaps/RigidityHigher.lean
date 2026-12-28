import KerrGaps.RigiditySpin

/-!
# Why the spin endpoint does not fix higher tidal orders

Use radius as independent variable in the dilute atmosphere. Write its
outer radius as R = u², so ε_R = R^(-17/2) = 1/u^17. The local estimates
are conditional on staying in a bounded range. They are only required
for the spin near its limit and for a multipole when its final magnitude
is bounded. Construction of regular atmospheric backgrounds is separate.
-/

noncomputable section

namespace KerrGaps.Rigidity.Atmosphere

open Set Filter
open scoped Topology

/-- Spin variation, conditional on being near the limiting level. -/
structure SpinRate (q : ℝ → ℝ) (a u δ r C : ℝ) : Prop where
  start : 0 ≤ a
  span : a ≤ u^2
  cont : ContinuousOn q (Icc a (u^2))
  rate : ∀ x ∈ Ico a (u^2), |q x - δ| < r →
    ∃ d, HasDerivWithinAt q d (Ici x) x ∧ |d| ≤ C * x^7 / u^17

/-- The transformation from the normalized spin-rate estimate to the
radial bound. The positive constants absorb the bounded time factor. -/
theorem spin_rate {V t x d c C K u : ℝ} (hx : 0 < x)
    (hc : 0 < c) (hV : c ≤ V*x) (hC : 0 ≤ C)
    (ht : V-t ≤ K*x^2/u^17) (hd : |d| * x * V^6 ≤ C*(V-t)) :
    |d| ≤ (C*K/c^6)*x^7/u^17 := by
  have hh := hd.trans (mul_le_mul_of_nonneg_left ht hC)
  have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ x^5 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hV 6) (abs_nonneg d)
  apply le_of_mul_le_mul_right _ (pow_pos hc 6)
  refine h₁.trans ?_
  calc
    |d| * (V*x)^6 = |d| * x * V^6 * x^5 := by ring
    _ ≤ _ := hh'
    _ = _ := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
      ring

/-- The total possible spin increment is bounded by C/u even if the
profile has not yet been shown to remain in the local neighborhood. -/
theorem spin_bound {q : ℝ → ℝ} {a u δ r C : ℝ}
    (h : SpinRate q a u δ r C) (hu : 0 < u) (hC : 0 ≤ C)
    (hs : C * u⁻¹ + |q a - δ| < r) :
    |q (u^2) - δ| ≤ C * u⁻¹ + |q a - δ| := by
  let g := fun x : ℝ => C*x^8/u^17
  have dg (x : ℝ) : HasDerivWithinAt g (8*C*x^7/u^17) (Ici x) x := by
    convert ((((hasDerivAt_id' x).fun_pow 8).const_mul C).div_const
      (u^17)).hasDerivWithinAt using 1
    norm_num
    ring
  have hg : ContinuousOn g (Icc a (u^2)) :=
    (continuousOn_const.mul (continuousOn_id.pow 8)).div_const _
  have mg : MonotoneOn g (Icc a (u^2)) := by
    apply ordered hg
    intro x hx
    have hp := h.start.trans hx.1
    exact ⟨_,dg x,by positivity⟩
  have ht : g (u^2) = C * u⁻¹ := by unfold g; field_simp
  have ha : 0 ≤ g a := by unfold g; positivity
  have hh : g (u^2) - g a + |q a - δ| ≤ C * u⁻¹ + |q a - δ| := by
    linarith only [ht,ha]
  refine le_trans (local_to_global h.cont hg mg ?_ (hh.trans_lt hs)
    _ (right_mem_Icc.mpr h.span)) hh
  intro x hx hl
  obtain ⟨d,hd,hu'⟩ := h.rate x hx hl
  refine ⟨d,_,hd,dg x,hu'.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  have hp := h.start.trans hx.1
  linarith only [mul_nonneg hC (pow_nonneg hp 7)]

theorem spin_limit {q : ℕ → ℝ → ℝ} {a u : ℕ → ℝ} {δ r C : ℝ}
    (hu : Tendsto u atTop atTop) (hr : 0 < r) (hC : 0 ≤ C)
    (hq : Tendsto (fun n => q n (a n)) atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, SpinRate (q n) (a n) (u n) δ r C) :
    Tendsto (fun n => q n (u n ^ 2)) atTop (𝓝 δ) := by
  have hl : Tendsto (fun n => C * (u n)⁻¹ + |q n (a n) - δ|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,zero_add,Pi.inv_apply] using
      (hu.inv_tendsto_atTop.const_mul C).add (hq.sub (tendsto_const_nhds (x := δ))).abs
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h,hu.eventually (eventually_gt_atTop 0),
    hl.eventually_lt_const hr,hl.eventually_lt_const hε] with n hn hp hs hb
  rw [Real.dist_eq]
  exact (spin_bound hn hp hC hs).trans_lt hb

/-- For order ℓ, the denominator exponent p is 2ℓ+1 in the magnetic
case and 2ℓ+2 in the electric case. The latter accounts for the factor V
in the electric contact. The time-to-radius conversion contributes x. -/
theorem multipole_rate {V t x d c C K u : ℝ} {p : ℕ}
    (hx : 0 < x) (hv : 0 < V) (hu : 0 < u)
    (hc : 0 < c) (hK : 0 < K) (hV : V*x ≤ C)
    (ht : K*x^2/u^17 ≤ V-t) (hd : c*(V-t) ≤ d * x * V^p) :
    (c*K/C^p) * x^(p+1) / u^17 ≤ d := by
  have hC := (mul_pos hv hx).trans_le hV
  have hh := (mul_le_mul_of_nonneg_left ht hc.le).trans hd
  have hn : 0 ≤ d := by
    have hpos : 0 < c * (K * x^2 / u^17) := by positivity
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left (hpos.le.trans hh) (pow_pos hv p)) hx
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hv hx).le hV p) hn
  have h₂ := mul_le_mul_of_nonneg_right hh (pow_nonneg hx.le p)
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hC p) hx)
  calc
    c*K/C^p * x^(p+1) / u^17 * (C^p*x) = c*(K*x^2/u^17)*x^p := by
      rw [pow_succ]
      field_simp
    _ ≤ _ := h₂
    _ = d * (V*x)^p * x := by rw [mul_pow]; ring
    _ ≤ d * (C^p*x) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hx.le

/-- Local comparison needed only on the radial interval [R/3,R/2].
The endpoints are bounded by the sign and the vacuum sandwich. -/
structure Window (γ : ℝ → ℝ) (u B c : ℝ) (p : ℕ) : Prop where
  cont : ContinuousOn γ (Icc (u^2/3) (u^2/2))
  lower : 0 ≤ γ (u^2/3)
  upper : γ (u^2/2) ≤ B
  rate : ∀ x ∈ Ico (u^2/3) (u^2/2),
    ∃ d, HasDerivWithinAt γ d (Ici x) x ∧ c * x^(p+1) / u^17 ≤ d

theorem window_bound {γ : ℝ → ℝ} {u B c : ℝ} {p : ℕ}
    (h : Window γ u B c p) (hu : 1 ≤ u) (hc : 0 < c) :
    (c / (6 * 3^(p+1))) * ((u^2)^(p+2) / u^17) ≤ B := by
  have hp : 0 < u := by linarith
  let k := c * (u^2/3)^(p+1) / u^17
  have hi := increment_le (f := fun z => k*z) (a := u^2/3) (b := u^2/2)
    (by nlinarith) (continuousOn_const.mul continuousOn_id) h.cont (by
      intro x hx
      obtain ⟨d,hd,hl⟩ := h.rate x hx
      refine ⟨_,d,((hasDerivAt_id' x).const_mul k).hasDerivWithinAt,hd,?_⟩
      rw [mul_one]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.1 _) hc.le)
        (pow_nonneg hp.le 17)).trans hl)
  have he : c / (6 * 3^(p+1)) * ((u^2)^(p+2) / u^17) =
      k * (u^2/2) - k * (u^2/3) := by
    unfold k
    rw [div_pow,pow_succ (u^2) (p+1)]
    field_simp
    ring
  linarith only [he,hi,h.lower,h.upper]

/-- At p=7 the bound grows at least linearly in u = √R. -/
theorem growth {p : ℕ} (hp : 7 ≤ p) {u : ℝ} (hu : 1 ≤ u) :
    u ≤ (u^2)^(p+2) / u^17 := by
  have hpos : 0 < u := by linarith
  apply (le_div_iff₀ (pow_pos hpos 17)).mpr
  rw [← pow_mul]
  have hpow : 18 ≤ 2*(p+2) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hp 2)
  exact (show u*u^17 = u^18 by ring).trans_le (pow_le_pow_right₀ hu hpow)

/-- A bounded final response would give local estimates on its own
bounded range. The lower constant may depend on that range. -/
def BoundedWindows (u B : ℕ → ℝ) (p : ℕ) : Prop :=
  ∀ M : ℝ, ∃ c > 0, ∀ᶠ n in atTop, B n ≤ M →
    ∃ γ : ℝ → ℝ, Window γ (u n) (B n) c p

theorem diverges {u B : ℕ → ℝ} {p : ℕ}
    (hu : Tendsto u atTop atTop) (hp : 7 ≤ p) (h : BoundedWindows u B p) :
    Tendsto B atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨c,hc,hw⟩ := h M
  let k : ℝ := c / (6 * 3^(p+1))
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [hw,hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (M/k))] with n hn h₁ h₂
  rcases le_total M (B n) with hle | hle
  · exact hle
  obtain ⟨γ,hγ⟩ := hn hle
  have hl : M ≤ k * u n := by rw [mul_comm]; exact (div_le_iff₀ hk).mp h₂
  exact hl.trans ((mul_le_mul_of_nonneg_left (growth hp h₁) hk.le).trans
    (window_bound hγ h₁ hc))

/-- The same atmospheres can preserve the spin endpoint and force both
electric and magnetic magnitudes of each fixed order ℓ≥3 to diverge. -/
theorem contrast {u a M L : ℕ → ℝ} {q : ℕ → ℝ → ℝ} {δ r C : ℝ} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hu : Tendsto u atTop atTop) (hr : 0 < r) (hC : 0 ≤ C)
    (hq : Tendsto (fun n => q n (a n)) atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, SpinRate (q n) (a n) (u n) δ r C)
    (hm : BoundedWindows u M (2*ℓ+1)) (hl : BoundedWindows u L (2*ℓ+2)) :
    Tendsto (fun n => q n (u n ^ 2)) atTop (𝓝 δ) ∧
    Tendsto M atTop atTop ∧ Tendsto L atTop atTop := by
  have h₁ : 7 ≤ 2*ℓ+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hℓ) 1
  have h₂ : 8 ≤ 2*ℓ+2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hℓ) 2
  exact ⟨spin_limit hu hr hC hq h,diverges hu h₁ hm,
    diverges hu ((show 7 ≤ 8 by decide).trans h₂) hl⟩

end KerrGaps.Rigidity.Atmosphere
