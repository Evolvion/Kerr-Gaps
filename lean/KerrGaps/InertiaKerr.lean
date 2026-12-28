import KerrGaps.RigidityBridgeReadout
import KerrGaps.RatioBridgeCenter

/-!
# Strict dipole separation from the Kerr response

At a fixed A the equation i=4 determines a rational comparison slope in
H. Its vacuum rate vanishes. The nonnegative forcing away from vacuum
is strictly positive near a regular center, where the normalized electric
flux implies t<V. No separate dipole sign or initial separation is needed.
-/

noncomputable section
namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp
open scoped Topology

namespace KerrDipole

def den (h : ℝ) : ℝ := 3-3*h^2+h^4
def curve (h : ℝ) : ℝ := h*(3-h^2)/den h
def slope (h : ℝ) : ℝ := (9-6*h^4+h^6)/(den h)^2
def comparison (A : ℝ) : ℝ := curve (H A)
def speed (A : ℝ) : ℝ := slope (H A)*(H A/V A)

theorem den_pos {h : ℝ} (hh : 0 < h) (hu : h < 1) : 0 < den h := by
  unfold den
  nlinarith only [hh, hu, sq_nonneg (h^2), pow_lt_one₀ hh.le hu (by norm_num : 2 ≠ 0)]

theorem curve_pos {h : ℝ} (hh : 0 < h) (hu : h < 1) : 0 < curve h := by
  have ht := pow_lt_one₀ hh.le hu (by norm_num : 2 ≠ 0)
  exact div_pos (mul_pos hh (by linarith)) (den_pos hh hu)

theorem slope_pos {h : ℝ} (hh : 0 < h) (hu : h < 1) : 0 < slope h := by
  have ht := pow_lt_one₀ hh.le hu (by norm_num : 4 ≠ 0)
  exact div_pos (by linarith only [ht, pow_pos hh 6]) (pow_pos (den_pos hh hu) 2)

theorem curve_deriv {h : ℝ} (hd : den h ≠ 0) : HasDerivAt curve (slope h) h := by
  have id' := hasDerivAt_id' h
  have h₂ := id'.fun_pow 2
  have hn := id'.fun_mul (h₂.const_sub 3)
  have he := ((h₂.const_mul 3).const_sub 3).fun_add (id'.fun_pow 4)
  apply (hn.fun_div he hd).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold slope den
  ring

theorem derivative {A : ℝ} (ha : 1 < A) : HasDerivAt comparison (-speed A) A := by
  have g := vacuum_geometry ha
  have d := curve_deriv (den_pos g.posH g.ltH).ne'
  apply (d.comp A ((hasDerivAt_id' A).fun_sub (Exterior.V_deriv ha))).congr_deriv
  have hv := V_pos ha
  unfold speed H
  field_simp
  ring

/-- Exact differential identity along t=V. -/
theorem vacuum {A : ℝ} (ha : 1 < A) :
    2+(A-4*V A)*comparison A-comparison A^2 = V A^2*speed A := by
  have g := vacuum_geometry ha
  have hh := g.posH
  have hv := g.pos
  have hd := den_pos hh g.ltH
  have he : (A-4*V A)*H A = (1+(H A)^2)/2-2*(1-(H A)^2) := by
    linarith only [g.idA, g.idC]
  have hc : V A*H A = (1-(H A)^2)/2 := by
    linarith only [g.idC]
  unfold comparison speed curve slope
  field_simp
  rw [he, hc]
  unfold den
  ring

/-- The gap to the Kerr response changes sign exactly at the comparison slope. -/
theorem readout {A h v c B : ℝ} (g : Ratio.Geometry A v h c) (hb : curve h < B) :
    4 < Matching.dipoleInertia A B h := by
  have hh := g.posH
  have hc := g.posC
  have hd := den_pos hh g.ltH
  have hb' := (curve_pos hh g.ltH).trans hb
  have hp : 0 < B+2*A-h := by linarith only [hb', g.red, g.pos, hh]
  have he : B+2*A-4*h-8*c^3*(B+2*A-h) = h^2*den h*(B-curve h) := by
    have ha : A = (1+h^2)/(2*h) := by
      apply (eq_div_iff (by positivity)).mpr
      linarith only [g.idA]
    unfold curve
    rw [ha, g.idC]
    field_simp
    unfold den
    ring
  unfold Matching.dipoleInertia
  rw [← g.idC]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [he, mul_pos (mul_pos (pow_pos hh 2) hd) (sub_pos.mpr hb)]

def gap (p : Region.Path) (x : ℝ) : ℝ := b p x - comparison (p.A x)
def coeff (p : Region.Path) (x : ℝ) : ℝ :=
  (p.A x-4*p.t x-b p x-comparison (p.A x))/p.A x
def forcing (A t : ℝ) : ℝ :=
  (V A-t)*(4*comparison A + 2*(V A+t)*speed A)/A

theorem forcing_sign {A t : ℝ} (ha : 1 < A) (ht : 0 < t) (hcap : t ≤ V A) :
    0 ≤ forcing A t ∧ (t < V A → 0 < forcing A t) := by
  have g := vacuum_geometry ha
  have hc : 0 < comparison A := curve_pos g.posH g.ltH
  have hs : 0 < speed A := mul_pos (slope_pos g.posH g.ltH) (div_pos g.posH g.pos)
  have he := add_pos (mul_pos (by norm_num : (0:ℝ) < 4) hc)
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (add_pos g.pos ht)) hs)
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hcap) he.le) g.posA.le,
    fun h => div_pos (mul_pos (sub_pos.mpr h) he) g.posA⟩

theorem rate {A : ℝ} (ha : 1 < A) (t b : ℝ) :
    Coupling.bRate (A+1) t b/A - (-speed A)*(Region.rateA A t/A) =
      (A-4*t-b-comparison A)/A*(b-comparison A)+forcing A t := by
  unfold Region.rateA Coupling.bRate forcing
  rw [← V_square ha]
  linear_combination A⁻¹ * vacuum ha

variable {p : Region.Path} {x : ℝ} (f : Region.Flow p x)

include f

theorem gap_derivative (y : ℝ) (hy : y < x) :
    HasDerivWithinAt (gap p) (coeff p y*gap p y+forcing (p.A y) (p.t y)) (Ici y) y := by
  have ha := f.low y hy.le
  apply ((db f y hy).fun_sub ((derivative ha).comp_hasDerivWithinAt y
    (f.da y hy))).congr_deriv
  exact rate ha _ _

theorem strict_center : ∀ᶠ y in atBot, p.t y < V (p.A y) := by
  filter_upwards [eventually_le_atBot x,
    (RatioBridge.normalized_center f).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    f.centerY.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with y hy hv ht
  have h := V_pos (f.low y hy)
  have hv' := (div_lt_iff₀ (pow_pos h 2)).mp hv
  have ht' := (lt_div_iff₀ (pow_pos (f.post y hy) 2)).mp ht
  nlinarith only [hv', ht', h]

theorem center : Tendsto (fun y => comparison (p.A y)) atBot (𝓝 2) := by
  have hh : Tendsto (fun y => H (p.A y)) atBot (𝓝 1) := by
    have hv : Tendsto (fun y => V (p.A y)) atBot (𝓝 0) := by
      simpa only [V,one_pow,sub_self,Real.sqrt_zero] using ((f.centerA.pow 2).sub_const 1).sqrt
    simpa only [H, sub_zero] using f.centerA.sub hv
  have hc : ContinuousAt curve 1 := (curve_deriv (by norm_num [den] : den 1 ≠ 0)).continuousAt
  have he : curve 1 = 2 := by norm_num [curve,den]
  rw [← he]
  exact hc.tendsto.comp hh

theorem above (vac : ∀ y < x, p.t y ≤ V (p.A y)) : comparison (p.A x) < b p x := by
  have cc : ContinuousOn (fun y => comparison (p.A y)) (Iic x) :=
    fun y hy => (derivative (f.low y hy)).continuousAt.comp_continuousWithinAt (f.ca y hy)
  have cg : ContinuousOn (gap p) (Iic x) := (cont_b f).sub cc
  have ck : ContinuousOn (coeff p) (Iic x) :=
    (((f.ca.sub (f.ct.const_mul 4)).sub (cont_b f)).sub cc).div f.ca
      (fun y hy => (f.posA y hy).ne')
  have hz : Tendsto (gap p) atBot (𝓝 0) := by
    have h := (db_center f).sub (center f)
    rwa [sub_self] at h
  apply sub_pos.mp
  change 0 < gap p x
  refine Comparison.from_center (r := fun y => forcing (p.A y) (p.t y))
    cg ck (gap_derivative f) hz ?_ ?_
  · have hn := (((f.centerA.sub (f.centert.const_mul 4)).sub (db_center f)).sub
      (center f)).eventually_lt_const (show (1:ℝ)-4*0-2-2 < 0 by norm_num)
    filter_upwards [eventually_lt_atBot x, hn, strict_center f] with y hy hneg hstrict
    exact ⟨div_nonpos_of_nonpos_of_nonneg hneg.le (f.posA y hy.le).le,
      (forcing_sign (f.low y hy.le) (f.post y hy.le) hstrict.le).2 hstrict⟩
  · intro y hy
    exact (forcing_sign (f.low y hy.le) (f.post y hy.le) (vac y hy)).1

end KerrDipole

variable {p : Region.Path} {x : ℝ}

/-- Every sphere along the projected flow is strictly above the Kerr readout.
The vacuum ceiling need only hold before the sphere. -/
theorem inertia_gt_four (f : Region.Flow p x)
    (vac : ∀ z < x, p.t z ≤ V (p.A z)) : 4 < inertia p x :=
  KerrDipole.readout (vacuum_geometry (f.low x le_rfl)) (KerrDipole.above f vac)

theorem PointData.kerr (f : PointData p x) (vac : ∀ z ≤ x, p.t z ≤ V (p.A z)) :
    4 ≤ inertia p x :=
  (inertia_gt_four f.flow (fun z hz => vac z hz.le)).le

end KerrGaps.Rigidity.Bridge
