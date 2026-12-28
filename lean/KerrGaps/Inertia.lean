import KerrGaps.Axial
import KerrGaps.Matching

/-!
# Upper comparison for the rotational dipole

The contact calculation is pointwise. Its inputs include the strict
separation from the moving equilibrium used in the paper. We also check
the vacuum readout and exhibit a regular uniform-density pressure profile
for which every positive dipole slope violates the Newtonian ceiling.
-/

noncomputable section
namespace KerrGaps.Inertia

open KerrGaps.Axial

variable {A B R b b' t H : ℝ}

/-- The derivative of the upper comparison curve in the A coordinate. -/
def upperSlope (A B : ℝ) : ℝ :=
  (2 + (4 - 3*A)*B - B^2) / ((A - 1)*(3 - A))

/-- The moving positive equilibrium decreases as A increases. -/
theorem equilibrium_order {A' R' : ℝ} (ha : A < A') (hr : 0 < R) (hr' : 0 < R')
    (he : 2 + (4 - 3*A)*R - R^2 = 0) (he' : 2 + (4 - 3*A')*R' - R'^2 = 0) :
    R' < R := by
  have hid : (2 + R*R')*(R - R') = 3*(A' - A)*R*R' := by
    linear_combination R * he' - R' * he
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 2 + R*R' by positivity)
  rw [hid]
  have hd := sub_pos.mpr ha
  positivity

theorem upper_slope_neg (ha : 1 < A) (hu : A < 3)
    (hr : 0 < R) (he : 2 + (4 - 3*A)*R - R^2 = 0) (hbr : R < B) :
    upperSlope A B < 0 := by
  have hb := hr.trans hbr
  have hp : 0 < B + R - (4 - 3*A) :=
    pos_of_mul_pos_right (show 0 < R * (B + R - (4 - 3*A)) by
      nlinarith only [he, mul_pos hr hb]) hr.le
  unfold upperSlope
  apply div_neg_of_neg_of_pos _ (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hu))
  nlinarith only [he, mul_pos (sub_pos.mpr hbr) hp]

theorem upper_contact_zero (ha : 1 < A) (hu : A < 3) (B : ℝ) :
    contact 1 2 A B (upperSlope A B) (A - 1) = 0 := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hu
  unfold contact rate delta upperSlope
  field_simp
  ring

theorem contact_input_deriv (A B dB t : ℝ) :
    HasDerivAt (fun z => contact 1 2 A B dB z) (-4*B + 4*t*dB) t := by
  have ht := hasDerivAt_id' t
  have hr := ((((hasDerivAt_const t ((2*1-1)*A)).fun_sub
    (ht.const_mul (4*1))).mul_const B).const_add 2).sub_const (B^2)
  have hd := ((((ht.fun_pow 2).const_mul 2).sub_const (A^2)).add_const 1).mul_const dB
  unfold contact rate delta
  convert (hr.fun_add hd).const_mul 1 using 1
  ring

theorem contact_input_neg {dB : ℝ} (hb : 0 < B) (hd : dB < 0) (ht : 0 ≤ t) :
    -4*B + 4*t*dB < 0 := by
  nlinarith only [hb, mul_nonpos_of_nonneg_of_nonpos ht hd.le]

/-- Strict upper comparison at every input above the zero-mass orbit. -/
theorem upper_contact_neg (ha : 1 < A) (hu : A < 3)
    (hb : 0 < B) (hd : upperSlope A B < 0) (ht : A - 1 < t) :
    contact 1 2 A B (upperSlope A B) t < 0 := by
  have hz := upper_contact_zero ha hu B
  have hid : contact 1 2 A B (upperSlope A B) t =
      (t - (A - 1)) * (-4*B + 4*((t + A - 1)/2)*upperSlope A B) := by
    unfold contact rate delta at hz ⊢
    linear_combination hz
  rw [hid]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ht) (contact_input_neg hb hd (by linarith))

/-- The rate of b-B is strictly smaller than its homogeneous term. -/
theorem upper_gap_rate (ha : 1 < A) (hu : A < 3) (hr : 0 < R)
    (he : 2 + (4 - 3*A)*R - R^2 = 0) (hbr : R < B) (ht : A - 1 < t) (b : ℝ) :
    rate 1 2 A b t - upperSlope A B * (-delta A t) <
      (A - 4*t - b - B) * (b - B) := by
  have hneg := upper_contact_neg ha hu (hr.trans hbr) (upper_slope_neg ha hu hr he hbr) ht
  linarith only [hneg, gap_identity 1 2 A b B (upperSlope A B) t]

/-- The vacuum compactness is c = (1-H²)/2. This is c² Γ(A,b). -/
def scaled (A b H : ℝ) : ℝ :=
  ((1 - H^2) / 2)^2 * Matching.dipoleInertia A b H

theorem scaled_formula (hh : 0 < H) (hu : H < 1)
    (ha : 2*A*H = 1 + H^2) (hb : 0 ≤ b) :
    scaled A b H = (1 + b*H - 3*H^2) / ((1 - H^2)*(1 + b*H)) := by
  have hf : 0 < 1 - H^2 := by nlinarith
  have hd : 0 < b + 2*A - H := by
    apply pos_of_mul_pos_right _ hh.le
    nlinarith only [ha, mul_nonneg hb hh.le]
  have hnum : (b + 2*A - 4*H)*(1 + b*H) = (1 + b*H - 3*H^2)*(b + 2*A - H) := by
    linear_combination 3*H * ha
  unfold scaled Matching.dipoleInertia
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination ((1 - H^2)^3 / 4) * hnum

theorem scaled_strict_mono (hh : 0 < H) (hu : H < 1)
    (ha : 2*A*H = 1 + H^2) (hb : 0 ≤ b) (hbb : b < b') :
    scaled A b H < scaled A b' H := by
  have hf : 0 < 1 - H^2 := by nlinarith
  have hb' := hb.trans_lt hbb
  rw [scaled_formula hh hu ha hb, scaled_formula hh hu ha hb'.le]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  convert mul_pos (mul_pos (show 0 < 3*H^3 by positivity) hf) (sub_pos.mpr hbb) using 1
  ring

theorem scaled_two (hh : 0 < H) (hu : H < 1) (ha : 2*A*H = 1 + H^2) :
    scaled A 2 H = (1 + 3*H) / ((1 + H)*(1 + 2*H)) := by
  have hf : 0 < 1 - H^2 := by nlinarith
  rw [scaled_formula hh hu ha (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

theorem scaled_cap (hh : 0 < H) (hu : H < 1)
    (ha : 2*A*H = 1 + H^2) (hb : 0 < b) (hb₂ : b < 2) :
    scaled A b H < (1 + 3*H) / ((1 + H)*(1 + 2*H)) ∧
      (1 + 3*H) / ((1 + H)*(1 + 2*H)) < 1 := by
  constructor
  · rw [← scaled_two hh hu ha]
    exact scaled_strict_mono hh hu ha hb.le hb₂
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [sq_pos_of_pos hh]

theorem surface_scaled {x : Matching.Surface} (p : Matching.Admissible x)
    (hc : x.c = (1 - x.h^2)/2) (hw : b + 2*x.A = x.W) :
    x.c^2 * x.Ibar = scaled x.A b x.h := by
  rw [Matching.inertia_slope p hc hw]
  unfold scaled
  rw [hc]

theorem surface_cap {x : Matching.Surface} (p : Matching.Admissible x)
    (hc : x.c = (1 - x.h^2)/2) (hw : b + 2*x.A = x.W)
    (hb : 0 < b) (hb₂ : b < 2) :
    0 < x.c^2 * x.Ibar ∧ x.c^2 * x.Ibar < 1 := by
  have hu : x.h < 1 := by nlinarith [p.c]
  have hcv : x.h * x.V = x.c := by unfold Matching.Surface.V; field_simp [p.h.ne']
  have ha : 2*x.A*x.h = 1 + x.h^2 := by
    unfold Matching.Surface.A
    nlinarith only [hc, hcv]
  refine ⟨mul_pos (pow_pos p.c _) (Matching.inertia_pos p), ?_⟩
  rw [surface_scaled p hc hw]
  exact (scaled_cap p.h hu ha hb hb₂).1.trans (scaled_cap p.h hu ha hb hb₂).2

/-- The sign relative to 2/3 is especially simple at large compactness. -/
theorem two_thirds_identity (hh : 0 < H) (hu : H < 1)
    (ha : 2*A*H = 1 + H^2) (hb : 0 ≤ b) :
    (1 - H^2)*(1 + b*H)*(3 * scaled A b H - 2) =
      1 - 7*H^2 + (1 + 2*H^2)*b*H := by
  have hf : 0 < 1 - H^2 := by nlinarith
  rw [scaled_formula hh hu ha hb]
  field_simp
  ring

/-- A uniform sphere with H = 3/8 has c = 55/128 and A = 73/48.
Every positive dipole slope gives I/(M R²) above 2/3. -/
theorem uniform_counterexample (hb : 0 < b) : 2/3 < scaled (73/48) b (3/8) := by
  have hid := two_thirds_identity (H := 3/8) (A := 73/48)
    (by norm_num) (by norm_num) (by norm_num) hb.le
  have hp : 0 < 3 * scaled (73/48) b (3/8) - 2 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ (1-(3/8:ℝ)^2)*(1+b*(3/8)) by
      exact mul_nonneg (by norm_num) (by positivity))
    rw [hid]
    linarith
  linarith

/-- The same example expressed directly in terms of the observable. -/
theorem uniform_surface {x : Matching.Surface} (p : Matching.Admissible x)
    (hc : x.c = 55/128) (hh : x.h = 3/8) (hw : b + 2*x.A = x.W) (hb : 0 < b) :
    2/3 < x.c^2 * x.Ibar := by
  have hv : x.c = (1 - x.h^2)/2 := by rw [hc, hh]; norm_num
  have ha : x.A = 73/48 := by
    unfold Matching.Surface.A Matching.Surface.V
    rw [hc, hh]
    norm_num
  rw [surface_scaled p hv hw, ha, hh]
  exact uniform_counterexample hb

/-- Pressure divided by energy density as a function of the local lapse
factor u = sqrt(1 - 2m/r) for this uniform sphere. -/
def uniformRatio (u : ℝ) : ℝ := (u - 3/8) / (9/8 - u)

theorem uniform_data :
    ((1 - (3/8:ℝ)^2)/2 = 55/128) ∧ (55/128:ℝ) < 4/9 ∧
    uniformRatio 1 = 5 ∧ uniformRatio (3/8) = 0 := by
  norm_num [uniformRatio]

/-- In units R = 1 the enclosed mass is (55/128)r³. The variable u
stays in the stated interval and the pressure is positive for r < 1. -/
theorem uniform_radius {r u : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hu : 0 ≤ u)
    (hm : u^2 = 1 - 2*(55/128)*r^2) :
    3/8 ≤ u ∧ u ≤ 1 ∧ (r < 1 → 0 < uniformRatio u) := by
  have hu₁ : u ≤ 1 := by nlinarith
  refine ⟨by nlinarith, hu₁, ?_⟩
  intro hlt
  have hlo : 3/8 < u := by nlinarith
  exact div_pos (sub_pos.mpr hlo) (by linarith)

/-- The pressure is finite and solves the scaled TOV equation.
For constant density D u = -(1-u²)/u and z = (1-u²)/2. -/
theorem uniform_pressure {u : ℝ} (hl : 3/8 ≤ u) (hu : u ≤ 1) :
    0 ≤ uniformRatio u ∧ uniformRatio u ≤ 5 ∧
    HasDerivAt uniformRatio ((3/4) / (9/8 - u)^2) u ∧
    (3/4) / (9/8 - u)^2 * (-(1-u^2)/u) =
      -(1 + uniformRatio u) * ((1-u^2)*(1 + 3*uniformRatio u)/(2*u^2)) := by
  have hd : 0 < 9/8 - u := by linarith
  have hp : 0 < u := by linarith
  unfold uniformRatio
  refine ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_iff₀ hd).mpr (by linarith), ?_, ?_⟩
  · have hid := hasDerivAt_id' u
    convert (hid.sub_const (3/8)).fun_div ((hasDerivAt_const u (9/8)).fun_sub hid) hd.ne'
      using 1
    ring
  · generalize hv : 9/8 - u = v at hd ⊢
    field_simp
    rw [← hv]
    ring

end KerrGaps.Inertia
end
