import KerrGaps.RigidityMagneticRate

/-!
# Uniform estimates for the magnetic readout

In the projected tail the constant 648(1+|S|)² works for both signs.
It does not depend on the duration of the tail or a bound on the slope.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Filter Sharp Sharp.Exterior
open Bridge (vacuum_geometry)

variable {σ A t b S : ℝ}

theorem State.abs (hs : State σ) : |σ| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

structure Zone (A : ℝ) : Prop where
  low : 1 < A
  high : A ≤ 5/3
  small : V A ≤ 4/3

namespace Zone

variable (f : Zone A)
include f

theorem grow_le (hs : State σ) : |grow σ A| ≤ 3 := by
  rw [abs_of_pos (grow_pos hs f.low)]
  rcases hs with rfl | rfl
  · rw [growth_plus]
    linarith only [(vacuum_geometry f.low).ltH]
  · rw [growth_minus]
    linarith only [f.high,f.small]

theorem linear_le : |linear A| ≤ 9 := by
  unfold linear
  apply abs_le.mpr
  constructor <;> linarith only [f.high, f.low, V_pos f.low, f.small]

theorem coeff_le : |coeff A| ≤ (V A)^5 := by
  have hh := (vacuum_geometry f.low).ltH
  rw [abs_of_pos (coeff_bounds f.low).1]
  exact ((coeff_bounds f.low).2.1.le).trans (mul_le_of_le_one_left
    (pow_pos (V_pos f.low) _).le hh.le)

theorem weight : 1/2 ≤ 5*(H A)^2 ∧ 5*(H A)^2 ≤ 5 := by
  have g := vacuum_geometry f.low
  constructor
  · nlinarith only [(g.outer f.high).1]
  · nlinarith only [g.ltH,g.posH]

theorem D_le : |D A| ≤ 5 := by
  have g := vacuum_geometry f.low
  have hh := (g.outer f.high).2.1
  have hp := g.posC
  have hv := g.pos
  rw [abs_of_pos (D_pos f.low)]
  unfold D
  linarith only [mul_le_mul (pow_le_pow_left₀ hp.le hh 2)
    (pow_le_pow_left₀ hv.le f.small 3) (pow_pos hv 3).le (by norm_num)]

theorem D_div_le : |D A/V A| ≤ 5 := by
  have g := vacuum_geometry f.low
  have hh := (g.outer f.high).2.1
  have hp := g.posC
  have hv := g.pos
  rw [abs_of_pos (div_pos (D_pos f.low) hv), show D A/V A = 5*(H A)^2*(V A)^4 by
    unfold D; field_simp]
  linarith only [mul_le_mul (pow_le_pow_left₀ hp.le hh 2)
    (pow_le_pow_left₀ hv.le f.small 2) (pow_pos hv 2).le (by norm_num)]

theorem z_le (S : ℝ) : |1-coeff A*S| ≤ 1+|S| := by
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul,abs_of_pos (coeff_bounds f.low).1]
  apply add_le_add le_rfl
  apply mul_le_of_le_one_left (abs_nonneg _)
  have g := vacuum_geometry f.low
  have hh := (g.outer f.high).2.1
  have hp := g.posC
  have hv := g.pos
  linarith only [(coeff_bounds f.low).2.2, mul_le_mul (pow_le_pow_left₀ hp.le hh 3)
    (pow_le_pow_left₀ hv.le f.small 2) (pow_pos hv 2).le (by norm_num)]

theorem clear_bound (hs : State σ) (S : ℝ) :
    |cleared σ A S (1-coeff A*S)| ≤ 73*(1+|S|)^2 := by
  have hz := f.z_le S
  have ht : |S| ≤ 1+|S| := by linarith
  have hp := f.grow_le hs
  have hl := f.linear_le
  have hd := f.D_le
  have hq := f.D_div_le
  unfold cleared
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_pow, hs.abs]
  calc
    _ ≤ 1*3*(1+|S|)^2 + 9*(1+|S|)*(1+|S|)*5 + (1+|S|)^2*5*5 := by gcongr
    _ = _ := by ring

theorem reduced_bound (hs : State σ) (ht : 0 ≤ t) (hcap : t ≤ V A) (S : ℝ) :
    |reduced σ A t S (1-coeff A*S)| ≤ 324*(1+|S|)^2 := by
  have hz := f.z_le S
  have hb : |S| ≤ 1+|S| := by linarith
  have hp := f.grow_le hs
  have hd := f.D_le
  have hc := f.clear_bound hs S
  have hv := V_pos f.low
  have hu : |1+t/V A| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [(div_le_one hv).mpr hcap]
  have hw : |(1-coeff A*S)*grow σ A + S*D A| ≤ (1+|S|)*3+(1+|S|)*5 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    gcongr
  unfold reduced
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul (2 * _),abs_mul 2,hs.abs,
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 4*1*(1+|S|)*((1+|S|)*3+(1+|S|)*5) + 2*2*(73*(1+|S|)^2) := by gcongr
    _ = _ := by ring

theorem speed_bound (hs : State σ) (ht : 0 ≤ t) (hcap : t ≤ V A) (hb : 0 ≤ b) :
    |speed σ A t b| *(V A)^5 ≤ 648*(1+|read σ A b|)^2*(V A-t) := by
  have hv := V_pos f.low
  have ha := zero_lt_one.trans f.low
  have hgap := sub_nonneg.mpr hcap
  have hh := f.weight.1
  have hr := congrArg (fun y : ℝ => |y|) (speed_eq hs f.low hb t)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (pow_pos hv 5),
    abs_of_pos (show 0 < 5*(H A)^2 by linarith only [hh]),
    abs_mul (V A-t),abs_of_nonneg hgap] at hr
  have hm := mul_le_mul_of_nonneg_left (f.reduced_bound hs ht hcap (read σ A b)) hgap
  have hy : 1/2 ≤ A*(5*(H A)^2) :=
    hh.trans (le_mul_of_one_le_left (by positivity) f.low.le)
  linarith only [hr,hm,mul_le_mul_of_nonneg_right hy
    (mul_nonneg (abs_nonneg (speed σ A t b)) (pow_pos hv 5).le)]

end Zone
end KerrGaps.Rigidity.Magnetic
end
