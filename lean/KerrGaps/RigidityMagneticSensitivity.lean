import KerrGaps.RigidityMagneticBounds

/-!
# Sensitivity of the vacuum slope

Uniform on bounded signed responses S and V⁵|S| ≤ 1/2, the derivative
with respect to S is comparable to V⁵. The derivative with respect to A
is bounded by a constant times 1/V. The rate proof also works outside
this cutoff, since the same factors cancel in the direct readout.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Sharp Sharp.Exterior

variable {σ A S : ℝ}

def curve (σ A S : ℝ) : ℝ := grow σ A+D A*S/(1-coeff A*S)

theorem slope_eq (σ : ℝ) (ha : 1 < A) (hz : 1-coeff A*S ≠ 0) :
    Vacuum.slope (G A) (F A) (grow σ A) (decay σ A) S = curve σ A S := by
  have hg := G_pos ha
  have hk := (coeff_bounds ha).1
  unfold Vacuum.slope F decay curve
  rw [show G A-S*(G A*coeff A) = G A*(1-coeff A*S) by ring]
  generalize he : 1-coeff A*S = u at hz ⊢
  field_simp
  subst u
  ring

theorem curve_id (σ : ℝ) (hz : 1-coeff A*S ≠ 0) :
    (1-coeff A*S)*(curve σ A S-grow σ A) = D A*S := by
  unfold curve
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hz]

theorem curve_read (σ : ℝ) (ha : 1 < A) (hz : 1-coeff A*S ≠ 0) :
    read σ A (curve σ A S) = S := by
  have hd := D_pos ha
  have hid : D A+coeff A*(curve σ A S-grow σ A) = D A/(1-coeff A*S) := by
    apply (eq_div_iff hz).mpr
    linear_combination coeff A * curve_id σ hz
  unfold read
  rw [hid]
  apply (div_eq_iff (div_ne_zero hd.ne' hz)).mpr
  rw [← mul_div_assoc, eq_div_iff hz,mul_comm]
  exact (curve_id σ hz).trans (mul_comm _ _)

theorem curve_inverse (hs : State σ) (ha : 1 < A) {b : ℝ} (hb : 0 ≤ b) :
    curve σ A (read σ A b) = b := by
  obtain ⟨hz,hx⟩ := read_id hs ha hb
  have hn := (hz.trans_ne (div_pos (D_pos ha) (denominator hs ha hb)).ne')
  unfold curve
  rw [← hx,mul_div_cancel_left₀ _ hn,add_sub_cancel]

theorem curve_response (σ : ℝ) (hz : 1-coeff A*S ≠ 0) :
    HasDerivAt (curve σ A) (D A/(1-coeff A*S)^2) S := by
  have h := hasDerivAt_id' S
  apply (((h.const_mul (D A)).fun_div ((h.const_mul (coeff A)).const_sub 1) hz).const_add
    (grow σ A)).congr_deriv
  congr 1
  ring

private theorem fixed_algebra (v s B l d k q : ℝ) (hv : 0 < v) (hz : 1-k*q ≠ 0) :
    -s*B/v + ((-l*d/v^2*q)*(1-k*q)-d*q*(-(d/v^2*q)))/(1-k*q)^2 =
    -(s*B*v+l*(B+d*q/(1-k*q)-B)-(B+d*q/(1-k*q)-B)^2)/v^2 := by
  generalize he : 1-k*q = u at hz ⊢
  field_simp
  subst u
  ring

theorem curve_geometry (hs : State σ) (ha : 1 < A) (hz : 1-coeff A*S ≠ 0) :
    HasDerivAt (fun a => curve σ a S) (-phi σ A (curve σ A S)/(V A)^2) A := by
  have h := ((D_deriv ha).mul_const S).fun_div
    (((coeff_deriv ha).mul_const S).const_sub 1) hz
  apply ((grow_deriv hs ha).fun_add h).congr_deriv
  exact fixed_algebra _ _ _ _ _ _ _ (V_pos ha) hz

namespace Zone

variable (f : Zone A) (hfar : (V A)^5*|S| ≤ 1/2)
include f hfar

theorem far : 1-coeff A*S ∈ Icc (1/2 : ℝ) (3/2) := by
  have h : |coeff A*S| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right f.coeff_le (abs_nonneg _)).trans hfar
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith only [h₁,h₂]

theorem sensitivity (σ : ℝ) :
    ∃ d, HasDerivAt (curve σ A) d S ∧ d ∈ Icc ((V A)^5/5) (20*(V A)^5) := by
  obtain ⟨hl,hu⟩ := f.far hfar
  have hp : 0 < 1-coeff A*S := by linarith only [hl]
  have hv := pow_pos (V_pos f.low) 5
  refine ⟨_,curve_response σ hp.ne',?_⟩
  unfold D
  constructor
  · apply (le_div_iff₀ (pow_pos hp _)).mpr
    have hc : (1-coeff A*S)^2/5 ≤ 5*(H A)^2 := by
      nlinarith only [hp,hu,f.weight.1]
    linarith only [mul_le_mul_of_nonneg_right hc hv.le]
  · apply (div_le_iff₀ (pow_pos hp _)).mpr
    have hc : 5*(H A)^2 ≤ 20*(1-coeff A*S)^2 := by
      nlinarith only [hl,f.weight.2]
    linarith only [mul_le_mul_of_nonneg_right hc hv.le]

theorem derivative (hs : State σ) :
    ∃ d, HasDerivAt (fun a => curve σ a S) d A ∧ |d| * V A ≤ 292*(1+|S|)^2 := by
  have hl := (f.far hfar).1
  have hp : 0 < 1-coeff A*S := by linarith only [hl]
  have hv := V_pos f.low
  refine ⟨_,curve_geometry hs f.low hp.ne',?_⟩
  have h := f.clear_bound hs S
  rw [← clear_phi f.low (curve_id σ hp.ne'),abs_mul,abs_of_pos (pow_pos hp 2)] at h
  rw [abs_div,abs_neg,abs_of_pos (pow_pos hv 2),div_mul_eq_mul_div,
    show |phi σ A (curve σ A S)| * V A / (V A)^2 =
      |phi σ A (curve σ A S) / V A| by rw [abs_div,abs_of_pos hv]; field_simp]
  have hq : (1:ℝ)/4 ≤ (1-coeff A*S)^2 := by nlinarith only [hl]
  linarith only [h,mul_le_mul_of_nonneg_right hq (abs_nonneg (phi σ A (curve σ A S) / V A))]

end Zone
end KerrGaps.Rigidity.Magnetic
end
