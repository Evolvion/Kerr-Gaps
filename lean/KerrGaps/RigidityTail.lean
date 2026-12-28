import KerrGaps.Rigidity

/-!
# The cost of the exterior tail of a spin minimizing sequence

Here q is the locally matched spin excess, whose endpoint value is
Q̄ − 1. The rate bounds use a shared factor V⁶. The absolute inertia
estimate proved in RigidityBridgeInertia controls the reciprocal
inertia first and then the drift of each response.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- All functions use normalized time τ. The right end is any point
in the exterior after the chosen crossing at zero. -/
structure Tail where
  stop : ℝ
  q : ℝ → ℝ
  i : ℝ → ℝ
  V : ℝ → ℝ
  t : ℝ → ℝ
  dq : ℝ → ℝ
  di : ℝ → ℝ

namespace Tail

/-- The lower spin rate and absolute inertia rate are written with all
denominators cleared. K is a common positive constant on a sequence. -/
structure Estimates (s : Tail) (K δ : ℝ) : Prop where
  time : 0 ≤ s.stop
  pos : 0 < K
  base : δ ≤ s.q 0
  cq : ContinuousOn s.q (Icc 0 s.stop)
  ci : ContinuousOn s.i (Icc 0 s.stop)
  ip : ∀ x ∈ Icc 0 s.stop, 0 < s.i x
  geometry : ∀ x ∈ Ico 0 s.stop,
    0 < s.V x ∧ s.V x ≤ 4/3 ∧ 0 ≤ s.t x ∧ s.t x ≤ s.V x
  derivQ : ∀ x ∈ Ico 0 s.stop, HasDerivWithinAt s.q (s.dq x) (Ici x) x
  derivI : ∀ x ∈ Ico 0 s.stop, HasDerivWithinAt s.i (s.di x) (Ici x) x
  spin : ∀ x ∈ Ico 0 s.stop, s.V x - s.t x ≤ K * s.i x ^ 2 * s.V x ^ 6 * s.dq x
  inertia : ∀ x ∈ Ico 0 s.stop, |s.di x| * s.V x ^ 6 ≤ K * (s.V x - s.t x)

/-- A rate bound required only inside a neighborhood of the limiting
vacuum response. The electric exponent is 6, the magnetic exponent 5. -/
structure LocalRate (s : Tail) (f : ℝ → ℝ) (c r C : ℝ) (p : ℕ) : Prop where
  cont : ContinuousOn f (Icc 0 s.stop)
  rate : ∀ x ∈ Ico 0 s.stop, |f x - c| < r →
    ∃ d, HasDerivWithinAt f d (Ici x) x ∧ |d| * s.V x ^ p ≤ C * (s.V x - s.t x)

/-- Lower estimate for the reciprocal inertia. -/
def floorI (s : Tail) (K δ : ℝ) : ℝ :=
  (s.i 0)⁻¹ - K^2 * (s.q s.stop - δ)

namespace Estimates

variable {s : Tail} {K δ I : ℝ}

theorem dq_nonneg (h : s.Estimates K δ) {x : ℝ} (hx : x ∈ Ico 0 s.stop) :
    0 ≤ s.dq x := by
  obtain ⟨hv,_,_,ht⟩ := h.geometry x hx
  have hi := h.ip x (Ico_subset_Icc_self hx)
  have hk := h.pos
  exact nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr ht).trans (h.spin x hx)) (by positivity)

theorem mono (h : s.Estimates K δ) : MonotoneOn s.q (Icc 0 s.stop) :=
  ordered h.cq (fun x hx => ⟨_,h.derivQ x hx,h.dq_nonneg hx⟩)

/-- The common power of V cancels in the reciprocal estimate. -/
theorem reciprocal_rate (h : s.Estimates K δ) {x : ℝ} (hx : x ∈ Ico 0 s.stop) :
    s.di x / s.i x ^ 2 ≤ K^2 * s.dq x := by
  have hv := (h.geometry x hx).1
  have hi := h.ip x (Ico_subset_Icc_self hx)
  apply (div_le_iff₀ (pow_pos hi 2)).mpr
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_right _ (pow_pos hv 6)
  have he := (h.inertia x hx).trans (mul_le_mul_of_nonneg_left (h.spin x hx) h.pos.le)
  linarith only [he]

/-- The spin excess bounds the loss of reciprocal inertia up to every
time on the tail, even when the surface moves far out along the sequence. -/
theorem reciprocal (h : s.Estimates K δ) {x : ℝ} (hx : x ∈ Icc 0 s.stop) :
    s.floorI K δ ≤ (s.i x)⁻¹ := by
  have sub : Icc 0 x ⊆ Icc 0 s.stop := Icc_subset_Icc_right hx.2
  have ci : ContinuousOn (-s.i⁻¹) (Icc 0 x) :=
    ((h.ci.mono sub).inv₀ (fun y hy => (h.ip y (sub hy)).ne')).neg
  have cq : ContinuousOn (fun y => K^2 * s.q y) (Icc 0 x) :=
    continuousOn_const.mul (h.cq.mono sub)
  have H := increment_le hx.1 ci cq (by
    intro y hy
    have hy' : y ∈ Ico 0 s.stop := ⟨hy.1,hy.2.trans_le hx.2⟩
    refine ⟨_,_,((h.derivI y hy').inv (h.ip y (sub (Ico_subset_Icc_self hy))).ne').neg,
      (h.derivQ y hy').const_mul _, ?_⟩
    simpa [neg_div] using h.reciprocal_rate hy')
  change -(s.i x)⁻¹ - -(s.i 0)⁻¹ ≤ K^2 * s.q x - K^2 * s.q 0 at H
  have hl := h.mono hx (right_mem_Icc.mpr h.time) hx.2
  unfold floorI
  linarith only [H, mul_le_mul_of_nonneg_left hl (sq_nonneg K),
    mul_le_mul_of_nonneg_left h.base (sq_nonneg K)]

/-- A lower bound for the reciprocal yields the uniform factor two. -/
theorem bounded (h : s.Estimates K δ) (hI : 0 < I)
    (hs : (2 * I)⁻¹ ≤ s.floorI K δ) {x : ℝ} (hx : x ∈ Icc 0 s.stop) :
    s.i x ≤ 2 * I :=
  (inv_le_inv₀ (by positivity) (h.ip x hx)).mp (hs.trans (h.reciprocal hx))

/-- The normalized source (V-t)/V⁶ is dominated by a multiple of dq. -/
theorem source (h : s.Estimates K δ) (hI : 0 < I)
    (hs : (2 * I)⁻¹ ≤ s.floorI K δ)
    {x : ℝ} (hx : x ∈ Ico 0 s.stop) :
    s.V x - s.t x ≤ K * (2 * I)^2 * s.dq x * s.V x ^ 6 := by
  have hi := h.ip x (Ico_subset_Icc_self hx)
  have hb := h.bounded hI hs (Ico_subset_Icc_self hx)
  have dq := h.dq_nonneg hx
  have hk := h.pos
  have hsq := pow_le_pow_left₀ hi.le hb 2
  have h₁ := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ K * s.V x ^ 6 * s.dq x by positivity)
  linarith only [h₁, h.spin x hx]

/-- Comparison for the primitive of the normalized source. -/
theorem cumulative (h : s.Estimates K δ) (hI : 0 < I)
    (hs : (2 * I)⁻¹ ≤ s.floorI K δ)
    {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 s.stop))
    (hd : ∀ x ∈ Ico 0 s.stop,
      HasDerivWithinAt F ((s.V x - s.t x) / s.V x ^ 6) (Ici x) x) :
    F s.stop - F 0 ≤ K * (2 * I)^2 * (s.q s.stop - δ) := by
  have hk := h.pos
  have H := increment_le (g := fun x => K * (2 * I)^2 * s.q x) h.time hc
    (continuousOn_const.mul h.cq) (by
      intro x hx
      refine ⟨_,_,hd x hx,(h.derivQ x hx).const_mul _, ?_⟩
      exact (div_le_iff₀ (pow_pos (h.geometry x hx).1 6)).mpr (h.source hI hs hx))
  linarith only [H, mul_le_mul_of_nonneg_left h.base
    (show 0 ≤ K * (2 * I)^2 by positivity)]

/-- A local response estimate of order at most six propagates to vacuum.
No bound on the response outside the neighborhood is assumed. -/
theorem response (h : s.Estimates K δ) (hI : 0 < I)
    (hs : (2 * I)⁻¹ ≤ s.floorI K δ)
    {f : ℝ → ℝ} {c r C : ℝ} {p : ℕ} (hC : 0 ≤ C) (hp : p ≤ 6)
    (hr : s.LocalRate f c r C p)
    (hsmall : 6 * C * K * (2 * I)^2 * (s.q s.stop - δ) + |f 0 - c| < r) :
    ∀ x ∈ Icc 0 s.stop, |f x - c| ≤
      6 * C * K * (2 * I)^2 * (s.q s.stop - δ) + |f 0 - c| := by
  let L := 6 * C * K * (2 * I)^2
  let g := fun x => L * s.q x
  have hk := h.pos
  have hL : 0 ≤ L := by unfold L; positivity
  have cg : ContinuousOn g (Icc 0 s.stop) := continuousOn_const.mul h.cq
  have mg : MonotoneOn g (Icc 0 s.stop) := fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (h.mono hx hy hxy) hL
  have hbudget : g s.stop - g 0 + |f 0 - c| ≤ L * (s.q s.stop - δ) + |f 0 - c| := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left h.base hL]
  have H : ∀ x ∈ Icc 0 s.stop, |f x - c| ≤ g s.stop - g 0 + |f 0 - c| := by
    refine local_to_global hr.cont cg mg ?_ (hbudget.trans_lt hsmall)
    intro x hx hfc
    obtain ⟨d,hd,hf'⟩ := hr.rate x hx hfc
    refine ⟨d,_,hd,(h.derivQ x hx).const_mul L,?_⟩
    obtain ⟨hv,hu,_,_⟩ := h.geometry x hx
    apply le_of_mul_le_mul_right _ (pow_pos hv 6)
    have hpow : s.V x^6 ≤ 6*s.V x^p := by
      have hh := pow_le_pow_left₀ hv.le hu (6-p)
      have hh' : (4/3:ℝ)^(6-p) ≤ (4/3:ℝ)^6 :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have he := mul_le_mul_of_nonneg_right (hh.trans (hh'.trans
        (by norm_num : (4/3:ℝ)^6 ≤ 6))) (pow_pos hv p).le
      rw [← pow_add,Nat.sub_add_cancel hp] at he
      exact he
    have h₁ := mul_le_mul_of_nonneg_left hpow (abs_nonneg d)
    have h₂ := mul_le_mul_of_nonneg_left (h.source hI hs hx) hC
    unfold L
    linarith only [h₁,hf',h₂]
  exact fun x hx => (H x hx).trans hbudget

end Estimates
end Tail
end KerrGaps.Rigidity
