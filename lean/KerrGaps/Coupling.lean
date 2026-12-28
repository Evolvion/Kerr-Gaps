import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint comparison of the electric tide and the rotational dipole

Here s=A+1, the uniform input is a=s/2, Z=b-B and B' is the derivative
of the uniform dipole with respect to A. The variable t ranges over
the whole interval 0<t≤a, including the auxiliary extension a>V.
-/

noncomputable section
namespace KerrGaps.Coupling

open Set Filter
open scoped Topology

def μ (s : ℝ) : ℝ := s^2/8

def coreEq (s B B' : ℝ) : Prop :=
  s*(s-4)/2*B' = 2-(s+1)*B-B^2

/-- The stationary value B₀ and the direction of motion of B give the
rational estimates needed in the contact calculation. -/
theorem reference_bounds {s B B' B₀ : ℝ}
    (hs : 2 < s) (hs₄ : s < 4) (h₀ : 0 < B₀) (hroot : B₀^2+5*B₀ = 2)
    (hB : B₀ ≤ B) (hB' : B' ≤ 0) (hc : coreEq s B B') :
    1/3 < B ∧ B < 5/8 ∧ -(s/2)*B' < 3/8 := by
  have hs₀ : 0 < s := by linarith
  have hB₀ := h₀.trans_le hB
  have h₁ : 1/3 < B₀ := by
    by_contra h
    have hv : 0 ≤ (1/3-B₀)*(1/3+B₀) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by positivity)
    linarith
  have h₃ : B₀ < 3/8 := by
    by_contra h
    have hv : 0 ≤ (B₀-3/8)*(B₀+3/8) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by positivity)
    linarith
  unfold coreEq at hc
  have hsf : s*(s-4)/2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs₀.le (sub_nonpos.mpr hs₄.le)) (by positivity)
  have h₂ : B < 5/8 := by
    by_contra h
    have hp : 0 ≤ (B-5/8)*(B+5/8) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by positivity)
    linarith only [hc, mul_nonneg_of_nonpos_of_nonpos hsf hB',
      mul_pos (sub_pos.mpr hs) hB₀, hp, le_of_not_gt h]
  have hu : (4-s)*(-(s/2)*B') ≤ (4-s)*B₀ := by
    have hp : 0 ≤ (B-B₀)*(s+1+B+B₀) :=
      mul_nonneg (sub_nonneg.mpr hB) (by positivity)
    linarith only [hc, hp, hroot]
  exact ⟨h₁.trans_le hB, h₂, (le_of_mul_le_mul_left hu (sub_pos.mpr hs₄)).trans_lt h₃⟩

theorem mu_bounds {s : ℝ} (hs : 0 < s) (hs₄ : s < 4) :
    0 < μ s ∧ μ s < 2 := by
  unfold μ
  have h := mul_pos (sub_pos.mpr hs₄) (show 0 < 4+s by positivity)
  exact ⟨by positivity, by linarith only [h]⟩

/-- Uniform input sign, including the case μ>1 where the second term is
negative. The key numerator factors as (4-s)(24+s(8-s)). -/
theorem ceiling_bracket {s B Z : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hB : 1/3 < B) (hZ : 0 < Z) (hb : B+Z < 4/s) :
    0 < 2*B+(1-μ s)*Z := by
  rcases le_or_gt (μ s) 1 with hm | hm
  · linarith only [hB, mul_nonneg (sub_nonneg.mpr hm) hZ.le]
  · have h₁ : 0 < (4-s)*(24+s*(8-s)) := by
      have h₈ : 0 < 8-s := by linarith
      exact mul_pos (sub_pos.mpr hs₄) (by positivity)
    have h₂ := mul_pos (sub_pos.mpr hB) (show 0 < s*(s^2+8) by positivity)
    have h₃ := mul_pos (sub_pos.mpr hm) (sub_pos.mpr ((lt_div_iff₀ hs).mp hb))
    have hp : 0 < s*(2*B+(1-μ s)*Z) := by
      unfold μ at h₃ ⊢
      linarith only [h₁, h₂, h₃]
    by_contra h
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h))

/-- Complete the square in the variable v=μZ. -/
theorem square_bound {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (v : ℝ) :
    -(p*(1+v)^2/s)+v ≤ s/(4*p)-1 := by
  field_simp
  linarith only [sq_nonneg (s-2*p*(1+v))]

/-- The control-dependent part cannot exceed -2. -/
theorem control_bound {s p : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hp : 0 < p) (hp₁ : p ≤ 1) :
    -p+s/(4*p)-1-4/(s*p^3) ≤ -2 := by
  have h₁ : s/(4*p) ≤ 1/p := by field_simp; linarith
  have h₂ : 1/p^3 ≤ 4/(s*p^3) := by field_simp; linarith
  have h₃ : 1 ≤ p+1/p^3-1/p := by
    have h := sub_nonneg.mpr hp₁
    have hh : 0 ≤ (1-p)*(1+p*(1-p)*(1+p)) := by positivity
    field_simp
    linarith only [hh]
  linarith only [h₁, h₂, h₃]

def quarter (s B B' Z t p : ℝ) : ℝ :=
  -p-p*(1+μ s*Z)^2/s-4/(s*p^3)+μ s*(B+Z-t*B')

theorem quarter_negative {s B B' Z t : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hB : B < 5/8) (hB' : B' ≤ 0) (hd : -(s/2)*B' < 3/8)
    (ht : 0 < t) (ha : t ≤ s/2) :
    quarter s B B' Z t (2*t/s) < 0 := by
  have hp : 0 < 2*t/s := by positivity
  have hp₁ : 2*t/s ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  obtain ⟨hm, hm₂⟩ := mu_bounds hs hs₄
  have hbound : μ s*(B-t*B') < 2 := by
    have h₁ : B-t*B' < 1 := by
      linarith only [hB, hd, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) hB']
    linarith only [hm₂, mul_lt_mul_of_pos_left h₁ hm]
  unfold quarter
  linarith only [hbound, square_bound hs hp (μ s*Z), control_bound hs hs₄ hp hp₁]

/-! ## Contact transport -/

def geom (s t : ℝ) : ℝ := (s-1)^2-1-2*t^2
def bRate (s t b : ℝ) : ℝ := 2+(s-1-4*t)*b-b^2
def tRate (s t T : ℝ) : ℝ := 4*t^2+(s-1)*T-T^2/t^2

/-- Rate of s²/T - 1 - μZ along the projected system. -/
def gapRate (s B B' Z T t : ℝ) : ℝ :=
  2*s*geom s t/T - s^2*tRate s t T/T^2 -
    s/4*geom s t*Z - μ s*(bRate s t (B+Z) - B'*geom s t)

/-- At a proposed contact, eliminate T from the rate. -/
def contactRate (s B B' Z t : ℝ) : ℝ :=
  (2/s + μ s*B')*geom s t - (4/s^2*(1+μ s*Z)^2)*t^2 -
    (s-1)*(1+μ s*Z) + s^2/t^2 - μ s*bRate s t (B+Z)

theorem contact_identity {s B B' Z T t : ℝ}
    (hs : 0 < s) (hT : 0 < T) (ht : 0 < t)
    (hc : s^2/T-1-μ s*Z = 0) :
    gapRate s B B' Z T t = contactRate s B B' Z t := by
  have hr : 1+μ s*Z = s^2/T := by linarith
  have hf : 2/s = 2*s/T-s/4*Z := by
    unfold μ at hr
    field_simp at hr ⊢
    linarith
  unfold gapRate contactRate tRate
  rw [hr, hf]
  field_simp
  ring

theorem ceiling_identity {s B B' : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hcore : coreEq s B B') (Z : ℝ) :
    contactRate s B B' Z (s/2) = μ s*Z*(2*B+(1-μ s)*Z) := by
  unfold coreEq at hcore
  have he : B' = (2-(s+1)*B-B^2)/(s*(s-4)/2) := by
    have hne : s*(s-4)/2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hs.ne' (sub_ne_zero.mpr hs₄.ne)) (by norm_num)
    exact (eq_div_iff hne).mpr (by linarith)
  have hne := sub_ne_zero.mpr hs₄.ne
  rw [he]
  unfold contactRate geom bRate μ
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- Differentiate only the control, keeping A, b and T fixed. -/
theorem contact_derivative {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (B B' Z : ℝ) :
    HasDerivAt (contactRate s B B' Z) (4*quarter s B B' Z t (2*t/s)) t := by
  have hi := hasDerivAt_id' t
  have h₂ := hi.fun_pow 2
  have hgeom := (h₂.const_mul 2).const_sub ((s-1)^2-1)
  have hb := ((((hi.const_mul 4).const_sub (s-1)).mul_const (B+Z)).const_add 2).sub_const
    ((B+Z)^2)
  have hD := (((((hgeom.const_mul (2/s + μ s*B')).sub
    (h₂.const_mul (4/s^2*(1+μ s*Z)^2))).sub_const
    ((s-1)*(1+μ s*Z))).add ((hasDerivAt_const t (s^2)).fun_div h₂
      (by exact pow_ne_zero 2 ht.ne'))).sub (hb.const_mul (μ s)))
  convert hD using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold quarter
  field_simp
  ring

/-- The derivative sign transports the ceiling value down to every
positive t, including the control of a star whose A is increasing. -/
theorem transport {s B B' Z t : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hB : B < 5/8) (hB' : B' ≤ 0) (hd : -(s/2)*B' < 3/8)
    (ht : 0 < t) (ha : t ≤ s/2) :
    contactRate s B B' Z (s/2) ≤ contactRate s B B' Z t := by
  rcases ha.eq_or_lt with he | h
  · rw [he]
  have hc : ContinuousOn (contactRate s B B' Z) (Icc t (s/2)) :=
    fun _ hx => (contact_derivative hs (ht.trans_le hx.1) B B' Z).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hq⟩ := exists_hasDerivAt_eq_slope (contactRate s B B' Z)
    (fun x => 4*quarter s B B' Z x (2*x/s)) h hc
    (fun _ hx => contact_derivative hs (ht.trans hx.1) B B' Z)
  have hneg : 4*quarter s B B' Z x (2*x/s) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (quarter_negative hs hs₄ hB hB' hd (ht.trans hx.1) hx.2.le)
  rw [hq] at hneg
  have hn := (div_lt_iff₀ (sub_pos.mpr h)).mp hneg
  rw [zero_mul] at hn
  exact (sub_neg.mp hn).le

/-- Strict sign at contact, using only the qualitative reference data
and the two bounds B<b<4/s on the actual dipole. -/
theorem contact_positive {s B B' B₀ Z T t : ℝ}
    (hs : 2 < s) (hs₄ : s < 4) (h₀ : 0 < B₀) (hroot : B₀^2+5*B₀ = 2)
    (hB : B₀ ≤ B) (hB' : B' ≤ 0) (hcore : coreEq s B B')
    (hZ : 0 < Z) (hb : B+Z < 4/s) (hT : 0 < T)
    (ht : 0 < t) (ha : t ≤ s/2) (hc : s^2/T-1-μ s*Z = 0) :
    0 < gapRate s B B' Z T t := by
  have hs₀ : 0 < s := by linarith
  obtain ⟨hl, hu, hd⟩ := reference_bounds hs hs₄ h₀ hroot hB hB' hcore
  rw [contact_identity hs₀ hT ht hc]
  apply lt_of_lt_of_le _ (transport hs₀ hs₄ hu hB' hd ht ha)
  rw [ceiling_identity hs₀ hs₄ hcore]
  exact mul_pos (mul_pos (mu_bounds hs₀ hs₄).1 hZ)
    (ceiling_bracket hs₀ hs₄ hl hZ hb)

/-! ## The continuous gap at the center and the two deficit bounds -/

def jointGap (s Z T : ℝ) : ℝ := s^2-T*(1+μ s*Z)

theorem gap_iff {s Z T : ℝ} (hT : 0 < T) :
    0 < jointGap s Z T ↔ μ s*Z < s^2/T-1 := by
  unfold jointGap
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ hT]
  constructor <;> intro h <;> linarith

theorem gap_zero {s Z T : ℝ} (hT : 0 < T) (h : jointGap s Z T = 0) :
    s^2/T-1-μ s*Z = 0 := by
  have he : s^2/T = 1+μ s*Z := by
    apply (div_eq_iff hT.ne').mpr
    unfold jointGap at h
    linarith
  linarith

/-- Convert strict comparison to the exact lower bound on X=N-T
and to the coarser one with denominator 24. -/
theorem deficit_bounds {s B Z T : ℝ} (hs : 0 < s) (hs₄ : s < 4)
    (hB : 0 < B) (hZ : 0 < Z) (hb : B+Z < 4/s) (hT : 0 < T)
    (hc : 0 < jointGap s Z T) :
    s^2/8*Z < s^2/T-1 ∧
      (s^2)^2*Z/(8+s^2*Z) < s^2-T ∧
      (s^2)^2*Z/24 < (s^2)^2*Z/(8+s^2*Z) := by
  have hzs : Z*s < 4 := by
    linarith only [(lt_div_iff₀ hs).mp hb, mul_pos hB hs]
  have hd : 8+s^2*Z < 24 := by
    linarith only [mul_lt_mul_of_pos_right hzs hs, hs₄]
  refine ⟨(gap_iff hT).mp hc, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 8+s^2*Z)).mpr
    unfold jointGap μ at hc
    linarith only [hc]
  · exact div_lt_div_of_pos_left (by positivity) (by positivity) hd

/-- A positive incoming derivative supplies a smaller value on the left. -/
theorem smaller_before {e : ℝ → ℝ} {a x d : ℝ} (h : a < x)
    (hd : HasDerivWithinAt e d (Iic x) x) (hpos : 0 < d) :
    ∃ y ∈ Ioo a x, e y < e x := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Iio x by simp)).mp
    (hd.mono Iio_subset_Iic_self)
  obtain ⟨y, hy, hv⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a x from Ioo_mem_nhdsLT h).and
    (hlim.eventually_const_lt hpos)).exists
  rw [slope_def_field] at hv
  have hneg := (lt_div_iff_of_neg (sub_neg.mpr hy.2)).mp hv
  rw [zero_mul] at hneg
  exact ⟨y, hy, sub_neg.mp hneg⟩

/-- Strict positive incoming rate at every zero excludes a first zero. -/
theorem first_contact {R : ℝ} {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc 0 R)) (h₀ : 0 < e 0)
    (hd : ∀ x ∈ Ioc 0 R, e x = 0 → ∃ d : ℝ, HasDerivWithinAt e d (Iic x) x ∧ 0 < d)
    {r : ℝ} (hr : r ∈ Icc 0 R) : 0 < e r := by
  let K := Icc 0 R ∩ e ⁻¹' ({0} : Set ℝ)
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (he.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  have zeroBefore {y : ℝ} (hy : y ∈ Icc 0 R) (hn : e y ≤ 0) :
      ∃ x ∈ K, x ≤ y := by
    have hc := he.mono (Icc_subset_Icc_right hy.2)
    obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' hy.1 hc
      (show (0 : ℝ) ∈ Icc (e y) (e 0) from ⟨hn, h₀.le⟩)
    exact ⟨x, ⟨⟨hx.1, hx.2.trans hy.2⟩, hx₀⟩, hx.2⟩
  by_contra hn
  obtain ⟨x, hx, _⟩ := zeroBefore hr (le_of_not_gt hn)
  obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn ⟨x, hx⟩
    (show ContinuousOn (fun u : ℝ => u) K from continuousOn_id)
  have hez : e z = 0 := hz.2
  have hz₀ : 0 < z := by
    rcases hz.1.1.eq_or_lt with heq | hp
    · rw [← heq] at hez
      exact False.elim (h₀.ne' hez)
    · exact hp
  obtain ⟨d, hde, hpos⟩ := hd z ⟨hz₀, hz.1.2⟩ hez
  obtain ⟨y, hy, hyz⟩ := smaller_before hz₀ hde hpos
  obtain ⟨w, hw, hwy⟩ := zeroBefore ⟨hy.1.le, hy.2.le.trans hz.1.2⟩
    (hyz.le.trans hez.le)
  exact (hwy.trans_lt hy.2).not_ge (hm hw)

/-- The two comparison faces for the rotational dipole. -/
theorem lower_face {s B B' t : ℝ} (hB : 0 < B) (hB' : B' ≤ 0)
    (hc : coreEq s B B') (ht : 0 < t) (ha : t < s/2) :
    0 < bRate s t B - B'*geom s t := by
  have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s/2+t by linarith) hB'
  have hh : 0 < 4*B-2*(s/2+t)*B' := by linarith only [hp, hB]
  unfold bRate geom
  unfold coreEq at hc
  linarith only [hc, mul_pos (sub_pos.mpr ha) hh]

theorem upper_face {s b t : ℝ} (hs : 2 < s) (hs₄ : s < 4)
    (ht : s-2 ≤ t) (hb : 4/s ≤ b) :
    0 < -4*geom s t/s^2-bRate s t b := by
  have hs₀ : 0 < s := by linarith
  have hb₁ : 1 < 4/s := (lt_div_iff₀ hs₀).mpr (by linarith)
  have h₀ : 0 < 2*(7*s-12)*(s-2)/s^2 := by
    have h₁ : 0 < s-2 := by linarith
    have h₂ : 0 < 7*s-12 := by linarith
    positivity
  have h₁ : 0 ≤ (t-(s-2))*(8*(t+(s-2))/s^2+16/s) := by
    have hh : 0 < t+(s-2) := by linarith
    exact mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have h₂ : 0 ≤ (b-4/s)*(b+4/s-(s-1-4*t)) :=
    mul_nonneg (sub_nonneg.mpr hb) (by linarith only [hs, ht, hb, hb₁])
  apply lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₀ h₁) h₂)
  unfold geom bRate
  field_simp
  ring

/-- This version permits equality at the center. A nonpositive value
would force a strictly negative minimum away from the center. -/
theorem from_zero {R : ℝ} {e : ℝ → ℝ} (he : ContinuousOn e (Icc 0 R))
    (h₀ : 0 ≤ e 0)
    (hd : ∀ x ∈ Ioc 0 R, e x ≤ 0 → ∃ d : ℝ, HasDerivWithinAt e d (Iic x) x ∧ 0 < d)
    {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 < e r := by
  by_contra hn
  obtain ⟨d, hde, hp⟩ := hd r hr (le_of_not_gt hn)
  obtain ⟨x, hx, hxr⟩ := smaller_before hr.1 hde hp
  have hxR : x ∈ Icc 0 R := ⟨hx.1.le, hx.2.le.trans hr.2⟩
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMinOn ⟨x, hxR⟩ he
  have hey := (hm hxR).trans_lt (hxr.trans_le (le_of_not_gt hn))
  have hy₀ : 0 < y := by
    rcases hy.1.eq_or_lt with heq | hpos
    · rw [← heq] at hey
      exact False.elim (hey.not_ge h₀)
    · exact hpos
  obtain ⟨d', hd', hp'⟩ := hd y ⟨hy₀, hy.2⟩ hey.le
  obtain ⟨w, hw, hwy⟩ := smaller_before hy₀ hd' hp'
  exact hwy.not_ge (hm ⟨hw.1.le, hw.2.le.trans hy.2⟩)

/-! ## Comparison along a regular star -/

/-- The projected flow with an arbitrary positive radial time scale. B and B'
are the uniform reference value and slope evaluated at the moving A.
Only incoming derivatives enter the comparison. -/
structure Star (R : ℝ) where
  s : ℝ → ℝ
  b : ℝ → ℝ
  T : ℝ → ℝ
  B : ℝ → ℝ
  B' : ℝ → ℝ
  t : ℝ → ℝ
  scale : ℝ → ℝ
  B₀ : ℝ
  root_pos : 0 < B₀
  root : B₀^2 + 5*B₀ = 2
  cs : ContinuousOn s (Icc 0 R)
  cb : ContinuousOn b (Icc 0 R)
  cT : ContinuousOn T (Icc 0 R)
  cB : ContinuousOn B (Icc 0 R)
  s₀ : s 0 = 2
  b₀ : b 0 = 2
  T₀ : T 0 = 0
  init : B 0 < 2
  bounds : ∀ x ∈ Ioc 0 R, 2 < s x ∧ s x < 4 ∧ s x-2 ≤ t x ∧
    t x < s x/2 ∧ 0 < T x ∧ 0 < scale x
  reference : ∀ x ∈ Ioc 0 R, B₀ ≤ B x ∧ B' x ≤ 0 ∧ coreEq (s x) (B x) (B' x)
  ds : ∀ x ∈ Ioc 0 R, HasDerivWithinAt s (scale x*geom (s x) (t x)) (Iic x) x
  db : ∀ x ∈ Ioc 0 R, HasDerivWithinAt b (scale x*bRate (s x) (t x) (b x)) (Iic x) x
  dT : ∀ x ∈ Ioc 0 R, HasDerivWithinAt T (scale x*tRate (s x) (t x) (T x)) (Iic x) x
  dB : ∀ x ∈ Ioc 0 R, HasDerivWithinAt B (B' x*(scale x*geom (s x) (t x))) (Iic x) x

variable {R : ℝ} (y : Star R)

theorem dipole_lower {r : ℝ} (hr : r ∈ Icc 0 R) : y.B r < y.b r := by
  have h₀ : 0 < (y.b-y.B) 0 := by
    rw [Pi.sub_apply, y.b₀]
    exact sub_pos.mpr y.init
  apply sub_pos.mp
  apply first_contact (y.cb.sub y.cB) h₀ _ hr
  intro x hx he
  obtain ⟨hs, _, ht, ha, _, hv⟩ := y.bounds x hx
  obtain ⟨hB, hB', hc⟩ := y.reference x hx
  have ht₀ : 0 < y.t x := by linarith
  have hp := lower_face (y.root_pos.trans_le hB) hB' hc ht₀ ha
  refine ⟨_, (y.db x hx).sub (y.dB x hx), ?_⟩
  rw [Pi.sub_apply, sub_eq_zero] at he
  rw [he]
  linarith only [mul_pos hv hp]

theorem dipole_upper {r : ℝ} (hr : r ∈ Ioc 0 R) : y.b r < 4/y.s r := by
  have hs₀ (x : ℝ) (hx : x ∈ Icc 0 R) : 0 < y.s x := by
    rcases hx.1.eq_or_lt with he | hp
    · rw [← he, y.s₀]
      norm_num
    · linarith only [(y.bounds x ⟨hp, hx.2⟩).1]
  have he : ContinuousOn (fun x => 4/y.s x-y.b x) (Icc 0 R) :=
    (continuousOn_const.div y.cs (fun x hx => (hs₀ x hx).ne')).sub y.cb
  apply sub_pos.mp
  apply from_zero he (by simp [y.s₀, y.b₀]; norm_num) _ hr
  intro x hx hh
  obtain ⟨hs, hs₄, ht, _, _, hv⟩ := y.bounds x hx
  have hsx := hs₀ x (Ioc_subset_Icc_self hx)
  have hp := upper_face hs hs₄ ht (sub_nonpos.mp hh)
  have hd := ((hasDerivAt_const x (4 : ℝ)).hasDerivWithinAt.fun_div
    (y.ds x hx) hsx.ne').sub (y.db x hx)
  refine ⟨_, hd, ?_⟩
  apply lt_of_lt_of_eq (mul_pos hv hp)
  field_simp
  ring

theorem gap_derivative {x : ℝ} (hx : x ∈ Ioc 0 R)
    (he : jointGap (y.s x) (y.b x-y.B x) (y.T x) = 0) :
    HasDerivWithinAt (fun v => jointGap (y.s v) (y.b v-y.B v) (y.T v))
      (y.scale x*y.T x*gapRate (y.s x) (y.B x) (y.B' x) (y.b x-y.B x) (y.T x) (y.t x))
      (Iic x) x := by
  obtain ⟨_, _, _, _, hT, _⟩ := y.bounds x hx
  have hz : 1+μ (y.s x)*(y.b x-y.B x) = y.s x^2/y.T x := by
    linarith only [gap_zero hT he]
  have h₂ := (y.ds x hx).fun_pow 2
  have hμ := h₂.div_const 8
  have hd := h₂.sub ((y.dT x hx).fun_mul
    ((hμ.fun_mul ((y.db x hx).sub (y.dB x hx))).const_add 1))
  convert hd using 1
  · rfl
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold gapRate
  unfold μ at hz ⊢
  rw [hz, add_sub_cancel]
  field_simp
  ring

/-- The gap remains strictly positive through the moving uniform join. -/
theorem gap_positive {r : ℝ} (hr : r ∈ Icc 0 R) :
    0 < jointGap (y.s r) (y.b r-y.B r) (y.T r) := by
  have he : ContinuousOn (fun x => jointGap (y.s x) (y.b x-y.B x) (y.T x)) (Icc 0 R) :=
    (y.cs.pow 2).sub (y.cT.mul (continuousOn_const.add
      (((y.cs.pow 2).div_const 8).mul (y.cb.sub y.cB))))
  apply first_contact he (by simp [jointGap, y.s₀, y.T₀]) _ hr
  intro x hx hgap
  obtain ⟨hs, hs₄, ht, ha, hT, hv⟩ := y.bounds x hx
  obtain ⟨hB, hB', hc⟩ := y.reference x hx
  have hZ := sub_pos.mpr (dipole_lower y (Ioc_subset_Icc_self hx))
  have hb : y.B x+(y.b x-y.B x) < 4/y.s x := by
    rw [add_sub_cancel]
    exact dipole_upper y hx
  have hp := contact_positive hs hs₄ y.root_pos y.root hB hB' hc hZ hb hT
    (show 0 < y.t x by linarith) ha.le (gap_zero hT hgap)
  exact ⟨_, gap_derivative y hx hgap, mul_pos (mul_pos hv hT) hp⟩

/-- The joint barrier and both lower bounds on the tidal deficit. -/
theorem coupling {r : ℝ} (hr : r ∈ Ioc 0 R) :
    let N := y.s r ^ 2
    let Z := y.b r - y.B r
    0 < Z ∧ y.b r < 4/y.s r ∧ N/8*Z < N/y.T r-1 ∧
      N^2*Z/(8+N*Z) < N-y.T r ∧ N^2*Z/24 < N^2*Z/(8+N*Z) := by
  obtain ⟨hs, hs₄, _, _, hT, _⟩ := y.bounds r hr
  have hZ := sub_pos.mpr (dipole_lower y (Ioc_subset_Icc_self hr))
  have hb := dipole_upper y hr
  have hB := y.root_pos.trans_le (y.reference r hr).1
  have hb' : y.B r+(y.b r-y.B r) < 4/y.s r := by rw [add_sub_cancel]; exact hb
  exact ⟨hZ, hb, deficit_bounds (by linarith only [hs]) hs₄ hB hZ hb' hT
    (gap_positive y (Ioc_subset_Icc_self hr))⟩

end KerrGaps.Coupling
