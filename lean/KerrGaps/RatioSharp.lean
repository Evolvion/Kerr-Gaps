import KerrGaps.RatioCenter

/-!
# Sharp uniform-sphere ratio bound

A positive divided rate gives a nonnegative incoming derivative on
a band of levels, including the surface. Monotonicity on a short
incoming interval then rules out even a first contact at the surface.
-/

noncomputable section
namespace KerrGaps.Ratio

open Set Filter
open scoped Topology

section Comparison

variable {a b d q u : ℝ} {e A : ℝ → ℝ}

/-- Incoming derivatives on the half-open interval suffice. A strictly
increasing affine perturbation handles zero derivatives at the endpoint. -/
theorem incoming_order (hab : a < b) (hc : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Ioc a b, ∃ r : ℝ, HasDerivWithinAt e r (Iic x) x ∧ 0 ≤ r) :
    e a ≤ e b := by
  by_contra! h
  let f := fun x => (b-a)*e x + (e a-e b)/2*x
  have hf : ContinuousOn f (Icc a b) :=
    (continuousOn_const.mul hc).add (continuousOn_const.mul continuousOn_id)
  have he : f b < f a := by
    unfold f
    linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn ⟨b, right_mem_Icc.mpr hab.le⟩ hf
  have ha : a < x := by
    rcases hx.1.eq_or_lt with heq | hp
    · exact False.elim (he.not_ge (heq ▸ (show f x ≤ f b from hm (right_mem_Icc.mpr hab.le))))
    · exact hp
  obtain ⟨r, hr, hp⟩ := hd x ⟨ha, hx.2⟩
  have hdf : HasDerivWithinAt f ((b-a)*r + (e a-e b)/2*1) (Iic x) x :=
    (hr.const_mul (b-a)).fun_add (((hasDerivAt_id' x).const_mul ((e a-e b)/2)).hasDerivWithinAt)
  obtain ⟨y, hy, hv⟩ := Coupling.smaller_before ha hdf
    (by linarith only [h, mul_nonneg (sub_nonneg.mpr hab.le) hp])
  exact hv.not_ge (hm ⟨hy.1.le, hy.2.le.trans hx.2⟩)

/-- An arbitrary number of exits from the outer region is permitted.
Only the values at its boundary and the rate on the band are used. -/
theorem outer_comparison (hab : a ≤ b) (hc : ContinuousOn e (Icc a b))
    (hg : ContinuousOn A (Icc a b)) (hq : 0 < q) (hl : q < u)
    (hstart : q < e a) (hend : A b ≤ d)
    (hjoin : ∀ x ∈ Icc a b, A x = d → q < e x)
    (hd : ∀ x ∈ Ioc a b, A x < d → 0 < e x → e x < u →
      ∃ r : ℝ, HasDerivWithinAt e r (Iic x) x ∧ 0 ≤ r) :
    q < e b := by
  by_contra! hn
  let K := (Icc a b ∩ A ⁻¹' Iic d) ∩ e ⁻¹' Iic q
  have hs : IsClosed (Icc a b ∩ A ⁻¹' Iic d) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((hc.mono inter_subset_left).preimage_isClosed_of_isClosed hs isClosed_Iic)
    (inter_subset_left.trans inter_subset_left)
  have hbk : b ∈ K := ⟨⟨right_mem_Icc.mpr hab, hend⟩, hn⟩
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn ⟨b, hbk⟩
    (show ContinuousOn (fun z : ℝ => z) K from continuousOn_id)
  have hex : e x ≤ q := hx.2
  have hax : a < x := hx.1.1.1.lt_of_ne (by
    intro he
    rw [← he] at hex
    exact hstart.not_ge hex)
  have hdx : A x < d :=
    (show A x ≤ d from hx.1.2).lt_of_ne (fun he => (hjoin x hx.1.1 he).not_ge hex)
  have prior (z : ℝ) (hz : z ∈ Icc a b) (hlt : z < x) (hgz : A z < d) : q < e z :=
    lt_of_not_ge (fun he => hlt.not_ge (hm (show z ∈ K from ⟨⟨hz, hgz.le⟩, he⟩)))
  have hi : Icc a b ∈ 𝓝[≤] x := Icc_mem_nhdsLE_of_mem ⟨hax, hx.1.1.2⟩
  have he : Tendsto e (𝓝[≤] x) (𝓝 (e x)) :=
    (hc x hx.1.1).mono_left (nhdsWithin_le_of_mem hi)
  have ha : ∀ᶠ z in 𝓝[≤] x, z ∈ Icc a b ∧ A z < d :=
    (eventually_mem_set.mpr hi).and
      (((hg x hx.1.1).mono_left (nhdsWithin_le_of_mem hi)).eventually_lt_const hdx)
  have hxe : e x = q := by
    refine hex.eq_or_lt.elim id ?_
    intro hlt
    obtain ⟨z, hzx, hz⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
      (ha.and (he.eventually_lt_const hlt))
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz (left_mem_Icc.mpr hzx.le)
    exact False.elim (h₃.not_ge (prior z h₁ hzx h₂).le)
  have hpos : 0 < e x := hxe.symm ▸ hq
  have hsmall : e x < u := hxe.symm ▸ hl
  obtain ⟨z, hzx, hz⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (ha.and ((he.eventually_const_lt hpos).and (he.eventually_lt_const hsmall)))
  have hz' := (hz (left_mem_Icc.mpr hzx.le)).1
  have hsub : Icc z x ⊆ Icc a b := fun y hy => (hz hy).1.1
  have ho : e z ≤ e x := by
    apply incoming_order hzx (hc.mono hsub)
    intro y hy
    obtain ⟨⟨hy', hyA⟩, h₁, h₂⟩ := hz (Ioc_subset_Icc_self hy)
    exact hd y ⟨hz'.1.1.trans_lt hy.1, hy'.2⟩ hyA h₁ h₂
  exact (prior z hz'.1 hzx hz'.2).not_ge (ho.trans hex)

end Comparison

namespace Profile

variable {R : ℝ} (p : Coupling.Star R)

def value (x : ℝ) : ℝ := L p x / I p x ^ 2

variable {p} {x B : ℝ}

theorem Regular.continuous (r : Regular p) : ContinuousOn (value p) (Ioc 0 R) :=
  (continuous_L p).div ((continuous_I p).pow 2) (fun _ hx => pow_ne_zero _ (r.I_pos hx).ne')

theorem Regular.level (r : Regular p) (hx : x ∈ Ioc 0 R) :
    L p x = value p x * I p x ^ 2 :=
  (div_mul_cancel₀ _ (pow_ne_zero _ (r.I_pos hx).ne')).symm

theorem Regular.deriv (r : Regular p) (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (value p)
      (speed p x * (lRate p x - 2*value p x*I p x*iRate p x) / I p x^2)
      (Iic x) x := by
  have hi := r.I_pos hx
  convert (deriv_L p hx).fun_div ((deriv_I p hx).fun_pow 2) (pow_ne_zero _ hi.ne') using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [r.level hx]
  field_simp

/-- On the full band of possible contact levels, the divided derivative is
strictly positive. This assertion includes the vacuum endpoint. -/
theorem Regular.band (r : Regular p) (hx : x ∈ Ioc 0 R) (ha : A p x ≤ 5/3)
    (hl : 0 ≤ value p x) (hu : value p x ≤ 1/240) :
    0 < lRate p x - 2*value p x*I p x*iRate p x := by
  have g := geometry p hx
  have hi := r.floor hx
  have he := r.level hx
  rw [inertia_eq p hx] at hi he ⊢
  exact sub_pos.mpr (contact_strict g g.kernel ha (dipole p hx).1 (dipole p hx).2 hi
    (post p hx) (r.input hx) (posT p hx) hl hu rfl he)

theorem Regular.nondecreasing (r : Regular p) (hx : x ∈ Ioc 0 R)
    (ha : A p x ≤ 5/3) (hl : 0 ≤ value p x) (hu : value p x ≤ 1/240) :
    ∃ d : ℝ, HasDerivWithinAt (value p) d (Iic x) x ∧ 0 ≤ d := by
  have hs : 0 ≤ speed p x :=
    mul_nonneg (p.bounds x hx).2.2.2.2.2.le (sub_nonneg.mpr (r.input hx))
  exact ⟨_, r.deriv hx, div_nonneg (mul_nonneg hs (r.band hx ha hl hu).le) (sq_nonneg _)⟩

/-- A finite central criterion avoiding any asymptotic normalization of i. -/
theorem Regular.seed (r : Regular p) (hx : x ∈ Ioc 0 R) (ha : A p x ≤ 5/3)
    (hy : p.T x/V p x^2 < 1/2) : 1/240 < value p x := by
  have g := geometry p hx
  have hl := g.low
  have hd := g.kernel.den g.posA g.pos (posT p hx)
  have hi := r.I_pos hx
  have hc : c p x^2*I p x < 9/10 := by
    rw [inertia_eq p hx]
    exact inertia_cap g ha (dipole p hx).1 (dipole p hx).2
  have hp := level_cap g ha hi hc (le_refl (1/240))
  have hs : 0 < U p x * (4*A p x - p.T x/V p x^2) :=
    mul_pos (g.kernel.pos g.posA g.pos) (by linarith only [hl, hy])
  unfold value L tide
  apply (lt_div_iff₀ (by positivity)).mpr
  apply (lt_div_iff₀ (mul_pos (by norm_num) hd)).mpr
  unfold U at hs
  linarith only [hp, hl, hy, mul_pos (pow_pos hi 2) hs]

theorem Regular.initial (r : Regular p) (hx : x ∈ Ioc 0 R) :
    ∃ a ∈ Ioo 0 x, 1/240 < value p a := by
  have ha : Tendsto (A p) (𝓝[>] 0) (𝓝 (A p 0)) :=
    (continuous_A p 0 (left_mem_Icc.mpr r.radius.le)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT r.radius))
  have he := ha.eventually_lt_const (show A p 0 < 5/3 by rw [(center p).1]; norm_num)
  have hf := r.flux.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨a, ha', hg, ht⟩ :=
    ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
      (he.and hf)).exists
  exact ⟨a, ha', r.seed ⟨ha'.1, ha'.2.le.trans hx.2⟩ hg.le ht⟩

theorem Regular.join (r : Regular p) (hx : x ∈ Ioc 0 R) (ha : A p x = 5/3) :
    target (p.B x) < value p x := by
  have g := geometry p hx
  obtain ⟨hv, hh, _⟩ := g.join ha
  have hk := g.kernel
  rw [ha, hv] at hk
  have hs : p.s x = 8/3 := by unfold A at ha; linarith only [ha]
  apply (lt_div_iff₀ (pow_pos (r.I_pos hx) 2)).mpr
  unfold L U
  rw [inertia_eq p hx, ha, hv, hh]
  exact crossing p hx hs hk

/-- The uniform reference takes the same dipole value at every crossing.
There is no monotonicity assumption on the actual geometric coordinate. -/
structure Join (p : Coupling.Star R) (B : ℝ) : Prop where
  lower : p.B₀ ≤ B
  trace : ∀ x ∈ Ioc 0 R, A p x = 5/3 → p.B x = B

/-- The sharp inequality holds on every outer sphere, even after re-entry. -/
theorem Regular.outer (r : Regular p) (j : Join p B) (hx : x ∈ Ioc 0 R)
    (ha : A p x ≤ 5/3) : target B < value p x := by
  obtain ⟨a, hz, hs⟩ := r.initial hx
  have hsub : Icc a x ⊆ Ioc 0 R :=
    fun _ hy => ⟨hz.1.trans_le hy.1, hy.2.trans hx.2⟩
  have hb := target_bounds p.root_pos p.root j.lower
  apply outer_comparison hz.2.le (r.continuous.mono hsub)
    ((continuous_A p).mono (hsub.trans Ioc_subset_Icc_self)) hb.1 hb.2 (hb.2.trans hs) ha
  · intro y hy he
    rw [← j.trace y (hsub hy) he]
    exact r.join (hsub hy) he
  · intro y hy hA h₁ h₂
    exact r.nondecreasing (hsub (Ioc_subset_Icc_self hy)) hA.le h₁.le h₂.le

/-- At the stellar surface the control equals V. The control ceiling
places that endpoint in the outer region, where the band argument applies. -/
theorem Regular.surface_bound (r : Regular p) (j : Join p B) :
    (72/(5*(308-81*Real.log 3)))/joinI B ^ 2 < L p R / I p R ^ 2 := by
  have hx : R ∈ Ioc 0 R := right_mem_Ioc.mpr r.radius
  have ha : V p R ≤ (A p R+1)/2 := by
    rw [← r.surface]
    unfold A
    linarith only [(p.bounds R hx).2.2.2.1]
  rw [← target_formula]
  exact r.outer j hx ((geometry p hx).surface ha)

end Profile
end KerrGaps.Ratio
end
