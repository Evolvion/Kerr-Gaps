import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pressure barrier under the dominant energy condition

Here z=m/r, f=h², u=4z. The inputs ψ and ψ' are values of the polynomial
and its u derivative. The coefficient check supplies pointwise signs.
The comparison allows an incoming derivative at a density jump.
-/

noncomputable section
namespace KerrGaps.Pressure

open Set Filter
open scoped Topology

def f (z : ℝ) : ℝ := 1-2*z
def slope (z P : ℝ) : ℝ := (z+P)/f z
def Pb (z ψ : ℝ) : ℝ := z*ψ
def Pb' (z ψ ψ' : ℝ) : ℝ := ψ + 4*z*ψ'
def Dp (u ψ ψ' : ℝ) : ℝ := u*(2-u)*(ψ-1)*ψ' + 2*ψ*(ψ-3+2*u)
def Jp (u ψ : ℝ) : ℝ := (8-4*u)*ψ-u*(1+ψ)^2

theorem residual_identity {z : ℝ} (hf : 0 < f z) (ψ ψ' : ℝ) :
    (Pb z ψ-z)*Pb' z ψ ψ' - 2*Pb z ψ*(1-slope z (Pb z ψ)) =
      z*Dp (4*z) ψ ψ'/(2*f z) := by
  unfold slope Dp Pb Pb'
  field_simp
  unfold f
  ring

theorem parabola_identity (z ψ : ℝ) :
    2*f z*Pb z ψ - (z+Pb z ψ)^2 = z*Jp (4*z) ψ/4 := by
  unfold f Pb Jp
  ring

theorem derivative_identity {z : ℝ} (hf : 0 < f z) (ψ ψ' : ℝ) :
    (Pb z ψ-z)*(Pb' z ψ ψ'+slope z (Pb z ψ)) =
      z*(2*Dp (4*z) ψ ψ'+Jp (4*z) ψ)/(4*f z) := by
  unfold slope Dp Jp Pb Pb'
  field_simp
  unfold f
  ring

/-- Convert the two polynomial signs to both differential barrier signs. -/
theorem barrier_signs {z ψ ψ' : ℝ} (hz : 0 < z) (hf : 0 < f z) (hψ : 1 < ψ)
    (hD : 0 ≤ Dp (4*z) ψ ψ') (hJ : 0 < Jp (4*z) ψ) :
    2*Pb z ψ*(1-slope z (Pb z ψ)) ≤ (Pb z ψ-z)*Pb' z ψ ψ' ∧
      0 < Pb' z ψ ψ' + slope z (Pb z ψ) := by
  constructor
  · apply sub_nonneg.mp
    rw [residual_identity hf]
    positivity
  · have hm : 0 < Pb z ψ-z := by
      unfold Pb
      linarith only [mul_pos hz (sub_pos.mpr hψ)]
    have hp : 0 < (Pb z ψ-z)*(Pb' z ψ ψ'+slope z (Pb z ψ)) := by
      rw [derivative_identity hf]
      positivity
    by_contra h
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt h))

/-- (D-2)(P-Pb) from the TOV equations DP=2P-(E+P)g and Dz=E-z. -/
def excessRate (z E P ψ ψ' : ℝ) : ℝ :=
  2*P-(E+P)*slope z P - Pb' z ψ ψ'*(E-z) - 2*(P-Pb z ψ)

theorem excess_identity (z E P ψ ψ' : ℝ) :
    excessRate z E P ψ ψ' =
      -(E-P)*(slope z P + Pb' z ψ ψ') -
      (P-Pb z ψ)*(Pb' z ψ ψ' + 2*slope z (Pb z ψ)+2*P/f z) -
      ((Pb z ψ-z)*Pb' z ψ ψ' - 2*Pb z ψ*(1-slope z (Pb z ψ))) := by
  unfold excessRate slope
  ring

/-- In the region of positive pressure excess the normalized excess decreases
and z increases. The latter sign excludes entry across the upper u endpoint. -/
theorem excess_negative {z E P ψ ψ' : ℝ} (hz : 0 < z) (hf : 0 < f z)
    (hψ : 1 < ψ) (hD : 0 ≤ Dp (4*z) ψ ψ') (hJ : 0 < Jp (4*z) ψ)
    (hE : P ≤ E) (hP : Pb z ψ < P) :
    excessRate z E P ψ ψ' < 0 ∧ 0 < E-z := by
  obtain ⟨hb, hbp⟩ := barrier_signs hz hf hψ hD hJ
  have hzb : z < Pb z ψ := by
    unfold Pb
    linarith only [mul_pos hz (sub_pos.mpr hψ)]
  have hb₀ : 0 < Pb z ψ := hz.trans hzb
  have hp₀ := hb₀.trans hP
  have hg : slope z (Pb z ψ) < slope z P :=
    div_lt_div_of_pos_right (by linarith) hf
  have hgb : 0 < slope z (Pb z ψ) := by unfold slope; positivity
  have ha : 0 < slope z P + Pb' z ψ ψ' := by linarith only [hg, hbp]
  have hc : 0 < Pb' z ψ ψ' + 2*slope z (Pb z ψ) + 2*P/f z := by
    have hpos : 0 < 2*P/f z := by positivity
    linarith only [hbp, hgb, hpos]
  constructor
  · rw [excess_identity]
    linarith only [hb, mul_nonneg (sub_nonneg.mpr hE) ha.le,
      mul_pos (sub_pos.mpr hP) hc]
  · linarith only [hzb, hE, hP]

/-! ## No entry from the center or across the endpoint of the barrier -/

/-- Take a maximum on the entire admissible subset, even if it is disconnected.
At a positive maximum the two incoming derivatives would give a still larger
admissible value immediately to its left. -/
theorem no_upcrossing {R zmax : ℝ} {e z : ℝ → ℝ}
    (he : ContinuousOn e (Icc 0 R)) (hz : ContinuousOn z (Icc 0 R))
    (h₀ : e 0 ≤ 0)
    (hd : ∀ x ∈ Ioc 0 R, z x ≤ zmax → 0 < e x →
      ∃ de dz : ℝ, HasDerivWithinAt e de (Iic x) x ∧
        HasDerivWithinAt z dz (Iic x) x ∧ de < 0 ∧ 0 < dz)
    {r : ℝ} (hr : r ∈ Icc 0 R) (hrz : z r ≤ zmax) : e r ≤ 0 := by
  let K := Icc 0 R ∩ z ⁻¹' Iic zmax
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hz.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left
  have hrK : r ∈ K := ⟨hr, hrz⟩
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn ⟨r, hrK⟩ (he.mono inter_subset_left)
  by_contra h
  have hex : 0 < e x := (lt_of_not_ge h).trans_le (hm hrK)
  have hx₀ : 0 < x := by
    rcases hx.1.1.eq_or_lt with heq | hp
    · exact False.elim (hex.not_ge (heq ▸ h₀))
    · exact hp
  obtain ⟨de, dz, hde, hdz, hde₀, hdz₀⟩ := hd x ⟨hx₀, hx.1.2⟩ hx.2 hex
  have hlim₁ := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Iio x by simp)).mp
    (hde.mono Iio_subset_Iic_self)
  have hlim₂ := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Iio x by simp)).mp
    (hdz.mono Iio_subset_Iic_self)
  obtain ⟨y, hy, hey, hzy⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo 0 x from
    Ioo_mem_nhdsLT hx₀).and ((hlim₁.eventually_lt_const hde₀).and
      (hlim₂.eventually_const_lt hdz₀))).exists
  rw [slope_def_field] at hey hzy
  have h₁ := (div_lt_iff_of_neg (sub_neg.mpr hy.2)).mp hey
  have h₂ := (lt_div_iff_of_neg (sub_neg.mpr hy.2)).mp hzy
  rw [zero_mul] at h₁ h₂
  have hyK : y ∈ K :=
    ⟨⟨hy.1.le, hy.2.le.trans hx.1.2⟩, (sub_neg.mp h₂).le.trans hx.2⟩
  exact (sub_pos.mp h₁).not_ge (hm hyK)

/-- Differentiate the normalized excess on the incoming side of each sphere.
At zero the continuous extension is used separately. -/
theorem excess_derivative {R x E ψ' : ℝ} {e z P ψ : ℝ → ℝ}
    (hx : x ∈ Ioc 0 R)
    (heq : ∀ r ∈ Ioc 0 R, e r = (P r - Pb (z r) (ψ (4*z r)))/r^2)
    (hz : HasDerivWithinAt z ((E-z x)/x) (Iic x) x)
    (hp : HasDerivWithinAt P ((2*P x-(E+P x)*slope (z x) (P x))/x) (Iic x) x)
    (hψ : HasDerivAt ψ ψ' (4*z x)) :
    HasDerivWithinAt e (excessRate (z x) E (P x) (ψ (4*z x)) ψ'/x^3) (Iic x) x := by
  have hx₀ := hx.1
  have hi : HasDerivWithinAt (fun y : ℝ => y) 1 (Iic x) x :=
    (hasDerivAt_id' x).hasDerivWithinAt
  have hb := hz.fun_mul (hψ.comp_hasDerivWithinAt x (hz.const_mul 4))
  have hd := (hp.sub hb).fun_div (hi.fun_pow 2) (by exact pow_ne_zero 2 hx₀.ne')
  have he : e =ᶠ[𝓝[≤] x] fun y => (P y - Pb (z y) (ψ (4*z y)))/y^2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hx₀)] with y hy hy₀
    exact heq y ⟨hy₀, le_trans hy hx.2⟩
  have he' := hd.congr_of_eventuallyEq_of_mem he (show x ∈ Iic x by simp)
  convert he' using 1
  simp only [Pi.sub_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold excessRate Pb Pb'
  field_simp

/-- Polynomial signs on [0,u_b] and the incoming TOV equations suffice for
the pressure barrier. No monotonicity of z is required away from an excess. -/
theorem pressure_ceiling {R : ℝ} {e z P E ψ ψ' : ℝ → ℝ}
    (he : ContinuousOn e (Icc 0 R)) (hz : ContinuousOn z (Icc 0 R))
    (h₀ : e 0 ≤ 0)
    (heq : ∀ r ∈ Ioc 0 R, e r = (P r - Pb (z r) (ψ (4*z r)))/r^2)
    (hphys : ∀ r ∈ Ioc 0 R, 0 < z r ∧ 0 < f (z r) ∧ P r ≤ E r)
    (hTOV : ∀ r ∈ Ioc 0 R,
      HasDerivWithinAt z ((E r-z r)/r) (Iic r) r ∧
      HasDerivWithinAt P ((2*P r-(E r+P r)*slope (z r) (P r))/r) (Iic r) r)
    (hpoly : ∀ u ∈ Icc (0 : ℝ) (102758/104279),
      HasDerivAt ψ (ψ' u) u ∧ 1 < ψ u ∧ 0 ≤ Dp u (ψ u) (ψ' u) ∧ 0 < Jp u (ψ u))
    {r : ℝ} (hr : r ∈ Ioc 0 R) (hu : 4*z r ≤ 102758/104279) :
    P r ≤ Pb (z r) (ψ (4*z r)) := by
  have hd (x : ℝ) (hx : x ∈ Ioc 0 R) (hxu : z x ≤ (102758/104279)/4)
      (hex : 0 < e x) :
      ∃ de dz : ℝ, HasDerivWithinAt e de (Iic x) x ∧
        HasDerivWithinAt z dz (Iic x) x ∧ de < 0 ∧ 0 < dz := by
    obtain ⟨hz₀, hf, hE⟩ := hphys x hx
    obtain ⟨hdz, hdp⟩ := hTOV x hx
    obtain ⟨hdψ, hψ, hD, hJ⟩ := hpoly (4*z x) ⟨by positivity, by linarith⟩
    have hx₀ := hx.1
    rw [heq x hx] at hex
    have hp := sub_pos.mp (by
      have h := (lt_div_iff₀ (by positivity : 0 < x^2)).mp hex
      rwa [zero_mul] at h)
    obtain ⟨he', hz'⟩ := excess_negative hz₀ hf hψ hD hJ hE hp
    exact ⟨_, _, excess_derivative hx heq hdz hdp hdψ, hdz,
      div_neg_of_neg_of_pos he' (by positivity), div_pos hz' hx₀⟩
  have nh := no_upcrossing he hz h₀ hd (Ioc_subset_Icc_self hr) (by linarith)
  rw [heq r hr] at nh
  have hr₀ := hr.1
  have h := (div_le_iff₀ (by positivity : 0 < r^2)).mp nh
  rw [zero_mul] at h
  exact sub_nonpos.mp h

/-! ## The maximum of A -/

def d (g : ℝ) : ℝ := 1+2*g-g^2

/-- The two algebraic relations at a stationary point. -/
theorem stationary_relations {z P g : ℝ}
    (hf : 0 < f z) (hg : f z*g = z+P) (hs : f z*d g = 1) :
    0 < d g ∧ 4*z = 2*g*(2-g)/d g ∧ (z+P)^2 = 2*f z*P := by
  have hd : 0 < d g := by
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos hf.le (le_of_not_gt h)
    linarith only [hs, hn]
  refine ⟨hd, ?_, ?_⟩
  · apply (eq_div_iff hd.ne').mpr
    unfold f at hs
    unfold d at hs ⊢
    linear_combination -2*hs
  · have hsq : f z*g^2 = 2*P := by
      unfold d at hs
      have hdef : f z = 1-2*z := rfl
      linarith only [hdef, hg, hs]
    rw [← hg]
    linear_combination f z*hsq

/-- Exact endpoint for u on the decreasing branch g≥269/230. -/
theorem maximum_u_bound {g : ℝ} (hd : 0 < d g) (hg : 269/230 ≤ g) :
    2*g*(2-g)/d g ≤ 102758/104279 := by
  apply (div_le_iff₀ hd).mpr
  have hp : 0 ≤ (g-269/230)*(g-191/230) :=
    mul_nonneg (sub_nonneg.mpr hg) (by linarith)
  unfold d
  linarith only [hp]

/-- The maximum lies on the increasing branch of the pressure parabola
if g≥1. A strictly positive Jp excludes this branch below the barrier. -/
theorem maximum_g_bound {z P g ψ : ℝ} (hz : 0 < z) (hf : 0 < f z)
    (hg : f z*g = z+P) (hs : f z*d g = 1)
    (hbar : 4*z ≤ 102758/104279 → P ≤ Pb z ψ ∧ 0 < Jp (4*z) ψ) :
    g < 269/230 := by
  by_contra h
  have hg₀ := le_of_not_gt h
  obtain ⟨hd, hu, he⟩ := stationary_relations hf hg hs
  obtain ⟨hP, hJ⟩ := hbar (hu.trans_le (maximum_u_bound hd hg₀))
  have hh : f z ≤ z+P := by
    have h₁ : 0 ≤ g-1 := by linarith
    linarith only [hg, mul_nonneg hf.le h₁]
  have hp : 0 ≤ (Pb z ψ-P)*(2*z+P+Pb z ψ-2*f z) :=
    mul_nonneg (sub_nonneg.mpr hP) (by linarith only [hh, hP])
  linarith only [parabola_identity z ψ, mul_pos hz hJ, he, hp]

theorem maximum_A_sq {g : ℝ} (hd : 0 < d g) (hg : 0 < g) (hb : g < 269/230) :
    (1+g)^2/d g < 499^2/104279 := by
  apply (div_lt_iff₀ hd).mpr
  have hp : 0 < (269-230*g)*(269+768*g) :=
    mul_pos (by linarith) (by positivity)
  unfold d
  linarith only [hp]

/-- The rational cutoff used here follows at any stationary point,
given the pressure comparison up to u_b and the sign of Jp there. -/
theorem maximum_A_bound {z h P g A ψ : ℝ}
    (hz : 0 < z) (hh : 0 < h) (hP : 0 < P) (hf : h^2 = f z)
    (hg : f z*g = z+P) (hA : A = h*(1+g))
    (hs : A^2-1-2*(h*g)^2 = 0)
    (hbar : 4*z ≤ 102758/104279 → P ≤ Pb z ψ ∧ 0 < Jp (4*z) ψ) :
    A < 499 / Real.sqrt 104279 := by
  have hf₀ : 0 < f z := by rw [← hf]; positivity
  have hs₀ : f z*d g = 1 := by
    rw [hA] at hs
    rw [← hf]
    unfold d
    linear_combination hs
  have hg₀ : 0 < g := by
    by_contra hnot
    have hn := mul_nonpos_of_nonneg_of_nonpos hf₀.le (le_of_not_gt hnot)
    linarith only [hn, hz, hP, hg]
  have hd := (stationary_relations hf₀ hg hs₀).1
  have hb := maximum_g_bound hz hf₀ hg hs₀ hbar
  have hsq : A^2 = (1+g)^2/d g := by
    apply (eq_div_iff hd.ne').mpr
    rw [hA, mul_pow, hf]
    linear_combination (1+g)^2*hs₀
  have hu : A^2 < (499 / Real.sqrt 104279)^2 := by
    rw [hsq, div_pow, Real.sq_sqrt (by positivity)]
    exact maximum_A_sq hd hg₀ hb
  by_contra hnot
  exact hu.not_ge (pow_le_pow_left₀ (by positivity) (le_of_not_gt hnot) 2)

/-- Combine the pressure comparison with the stationary-point identities.
At a maximum the latter follow from A=h(1+g) and the radial equation for A. -/
theorem pressure_maximum {R h g A : ℝ} {e z P E ψ ψ' : ℝ → ℝ}
    (he : ContinuousOn e (Icc 0 R)) (hz : ContinuousOn z (Icc 0 R))
    (h₀ : e 0 ≤ 0)
    (heq : ∀ r ∈ Ioc 0 R, e r = (P r - Pb (z r) (ψ (4*z r)))/r^2)
    (hphys : ∀ r ∈ Ioc 0 R, 0 < z r ∧ 0 < f (z r) ∧ P r ≤ E r)
    (hTOV : ∀ r ∈ Ioc 0 R,
      HasDerivWithinAt z ((E r-z r)/r) (Iic r) r ∧
      HasDerivWithinAt P ((2*P r-(E r+P r)*slope (z r) (P r))/r) (Iic r) r)
    (hpoly : ∀ u ∈ Icc (0 : ℝ) (102758/104279),
      HasDerivAt ψ (ψ' u) u ∧ 1 < ψ u ∧ 0 ≤ Dp u (ψ u) (ψ' u) ∧ 0 < Jp u (ψ u))
    {r : ℝ} (hr : r ∈ Ioc 0 R) (hh : 0 < h) (hP : 0 < P r) (hf : h^2 = f (z r))
    (hg : f (z r)*g = z r + P r) (hA : A = h*(1+g)) (hs : A^2-1-2*(h*g)^2 = 0) :
    A < 499 / Real.sqrt 104279 := by
  have hz₀ := (hphys r hr).1
  apply maximum_A_bound (ψ := ψ (4*z r)) hz₀ hh hP hf hg hA hs
  intro hu
  exact ⟨pressure_ceiling he hz h₀ heq hphys hTOV hpoly hr hu,
    (hpoly (4*z r) ⟨by positivity, hu⟩).2.2.2⟩

end KerrGaps.Pressure
