import KerrGaps.PressureExact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The pressure ceiling including one-sided TOV data at a density jump

Use the physical radius. The continuous functions μ=m/r³ and π=4πp
encode the regular central extension. The two traces of 4πr²ε are
allowed to differ. They cancel from the two derivatives of A.
-/

noncomputable section
namespace KerrGaps.Pressure

open Certificate Set Filter
open scoped Topology

structure Profile where
  μ : ℝ → ℝ
  π : ℝ → ℝ
  inside : ℝ → ℝ
  outside : ℝ → ℝ

namespace Profile

variable (b : Profile)

def z (r : ℝ) := r^2*b.μ r
def P (r : ℝ) := r^2*b.π r
def h (r : ℝ) := Real.sqrt (f (b.z r))
def t (r : ℝ) := (b.z r + b.P r)/b.h r
def A (r : ℝ) := b.h r + b.t r
def e (r : ℝ) := b.π r - b.μ r * psi (4*b.z r)
def rate (r : ℝ) := (2*b.P r-(b.t r)^2)/(r*b.h r)

def TOV (r E : ℝ) (s : Set ℝ) : Prop :=
  HasDerivWithinAt b.z ((E-b.z r)/r) s r ∧
  HasDerivWithinAt b.P ((2*b.P r-(E+b.P r)*slope (b.z r) (b.P r))/r) s r

structure Regular (R : ℝ) : Prop where
  radius : 0 < R
  mass : ContinuousOn b.μ (Icc 0 R)
  pressure : ContinuousOn b.π (Icc 0 R)
  center : b.π 0 ≤ 3*b.μ 0
  positive : ∀ r ∈ Ioc 0 R, 0 < b.z r ∧ 0 < f (b.z r) ∧ 0 ≤ b.P r
  surface : b.P R = 0
  dominant : ∀ r ∈ Ioc 0 R, b.P r ≤ b.inside r
  incoming : ∀ r ∈ Ioc 0 R, b.TOV r (b.inside r) (Iic r)
  outgoing : ∀ r ∈ Ioo 0 R, b.TOV r (b.outside r) (Ici r)

theorem e_eq {r : ℝ} (hr : 0 < r) :
    b.e r = (b.P r-Pb (b.z r) (psi (4*b.z r)))/r^2 := by
  unfold e P Pb z
  field_simp

theorem psi_center : psi 0 = 3 := by
  have ha (p : List ℤ) (hp : p.head? = some (3*scale)) :
      psiOf p 0 = 3 := by
    cases p with
    | nil => cases hp
    | cons a r =>
      have he : a = 3*scale := Option.some.inj hp
      rw [psiOf, cons, he, zero_mul, add_zero, Int.cast_mul, Int.cast_ofNat,
        mul_div_cancel_right₀ _ denom_pos.ne']
  exact ha witness order.2

private theorem rate_identity {u r z : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hu' : u^2 = f z) (P E : ℝ) :
    -(2*((E-z)/r))/(2*u) + ((((E-z)/r + (2*P-(E+P)*slope z P)/r)*u -
      (z+P)*(-(2*((E-z)/r))/(2*u)))/u^2) = (2*P-((z+P)/u)^2)/(r*u) := by
  unfold slope
  rw [← hu']
  field_simp
  ring

variable {b} {r R : ℝ}

theorem TOV.deriv {E : ℝ} {S : Set ℝ} (q : b.TOV r E S)
    (hr : 0 < r) (hf : 0 < f (b.z r)) : HasDerivWithinAt b.A (b.rate r) S r := by
  have hh : 0 < b.h r := Real.sqrt_pos.mpr hf
  have hd := ((q.1.const_mul 2).const_sub 1).sqrt hf.ne'
  have ht := (q.1.fun_add q.2).fun_div hd hh.ne'
  convert hd.fun_add ht using 1
  · rfl
  · exact (rate_identity hh hr (Real.sq_sqrt hf.le) (b.P r) E).symm

theorem left_sign {a : ℝ} {F : ℝ → ℝ} {d : ℝ} (hr : r ∈ Ioc a R)
    (hm : IsMaxOn F (Icc a R) r) (hd : HasDerivWithinAt F d (Iic r) r) : 0 ≤ d := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).mp
    (hd.mono Iio_subset_Iic_self)
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT hr.1] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ⟨hx.1.le, hx.2.le.trans hr.2⟩))
    (sub_nonpos.mpr hx.2.le)

theorem right_sign {a : ℝ} {F : ℝ → ℝ} {d : ℝ} (hr : r ∈ Ioo a R)
    (hm : IsMaxOn F (Icc a R) r) (hd : HasDerivWithinAt F d (Ici r) r) : d ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Ioi r by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  apply le_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT hr.2] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ⟨hr.1.le.trans hx.1.le, hx.2.le⟩))
    (sub_nonneg.mpr hx.1.le)


namespace Regular

variable (q : b.Regular R)

include q

theorem z_cont : ContinuousOn b.z (Icc 0 R) :=
  (continuousOn_id.pow 2).mul q.mass

theorem e_cont : ContinuousOn b.e (Icc 0 R) := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr
    (fun x => (psi_deriv witness x).continuousAt)
  exact q.pressure.sub (q.mass.mul (hc.comp_continuousOn (q.z_cont.const_mul 4)))

theorem e_center : b.e 0 ≤ 0 := by
  have h : b.z 0 = 0 := by simp [z]
  rw [e, h, mul_zero, psi_center]
  linarith only [q.center]

theorem regular_h (hr : r ∈ Icc 0 R) : 0 < b.h r := by
  rcases hr.1.eq_or_lt with he | hp
  · rw [← he]
    simp [h, z, f]
  · exact Real.sqrt_pos.mpr (q.positive _ ⟨hp,hr.2⟩).2.1

theorem regular_t (hr : r ∈ Ioc 0 R) : 0 < b.t r :=
  div_pos (add_pos_of_pos_of_nonneg (q.positive r hr).1 (q.positive r hr).2.2)
    (q.regular_h (Ioc_subset_Icc_self hr))

theorem A_cont : ContinuousOn b.A (Icc 0 R) := by
  have ch : ContinuousOn b.h (Icc 0 R) :=
    (continuousOn_const.sub (q.z_cont.const_mul 2)).sqrt
  have cp : ContinuousOn b.P (Icc 0 R) := (continuousOn_id.pow 2).mul q.pressure
  exact ch.add ((q.z_cont.add cp).div ch fun _ hx => (q.regular_h hx).ne')

theorem identities (hr : r ∈ Ioc 0 R) :
    (b.h r)^2 = f (b.z r) ∧ f (b.z r)*slope (b.z r) (b.P r) = b.z r+b.P r ∧
    b.h r*slope (b.z r) (b.P r) = b.t r ∧
    (b.A r)^2 - (b.t r)^2 = 1+2*b.P r := by
  have hh := q.regular_h (Ioc_subset_Icc_self hr)
  have hf := (q.positive r hr).2.1
  have hs : (b.h r)^2 = f (b.z r) := Real.sq_sqrt hf.le
  refine ⟨hs, mul_div_cancel₀ _ hf.ne', ?_, ?_⟩
  · unfold slope t
    rw [← hs]
    field_simp
  · have he : b.h r*b.t r = b.z r+b.P r := mul_div_cancel₀ _ hh.ne'
    unfold f at hs
    unfold A
    linear_combination hs + 2*he

/-- At the stellar surface t is positive, so A is greater than its
central value. This excludes the center as a point of maximum. -/
theorem center_lt_surface : b.A 0 < b.A R := by
  have hR : R ∈ Ioc 0 R := right_mem_Ioc.mpr q.radius
  have he : b.A 0 = 1 := by simp [A,h,t,f,z,P]
  have hp : 0 < b.A R := add_pos (q.regular_h (Ioc_subset_Icc_self hR)) (q.regular_t hR)
  have hs := (q.identities hR).2.2.2
  rw [he]
  nlinarith only [hp, hs, q.surface, sq_pos_of_pos (q.regular_t hR)]

theorem pressure_barrier (hr : r ∈ Ioc 0 R) (hu : 4*b.z r ≤ ub) :
    b.P r ≤ Pb (b.z r) (psi (4*b.z r)) :=
  pressure_ceiling q.e_cont q.z_cont q.e_center (fun _ hx => b.e_eq hx.1)
    (fun x hx => ⟨(q.positive x hx).1, (q.positive x hx).2.1, q.dominant x hx⟩)
    q.incoming valid hr hu

theorem stationary (hr : r ∈ Icc 0 R) (hm : IsMaxOn b.A (Icc 0 R) r) :
    r ∈ Ioc 0 R ∧ 0 < b.P r ∧ 2*b.P r = (b.t r)^2 := by
  have hr₀ : 0 < r := by
    rcases hr.1.eq_or_lt with he | hp
    · have h := hm (right_mem_Icc.mpr q.radius.le)
      rw [← he] at h
      exact False.elim (q.center_lt_surface.not_ge h)
    · exact hp
  have hx : r ∈ Ioc 0 R := ⟨hr₀,hr.2⟩
  have hd := mul_pos hr₀ (q.regular_h hr)
  have hf := (q.positive r hx).2.1
  have hl := left_sign hx hm ((q.incoming r hx).deriv hr₀ hf)
  have h₁ := (le_div_iff₀ hd).mp hl
  have hp : 0 < b.P r := by linarith only [h₁, sq_pos_of_pos (q.regular_t hx)]
  have hyr : r < R := hr.2.lt_of_ne (by
    intro he
    rw [he,q.surface] at hp
    exact lt_irrefl _ hp)
  have hy : r ∈ Ioo 0 R := ⟨hr₀,hyr⟩
  have hu := right_sign hy hm ((q.outgoing r hy).deriv hr₀ hf)
  exact ⟨hx, hp, by linarith only [h₁, (div_le_iff₀ hd).mp hu]⟩

/-- The ceiling follows from the regular TOV traces and the matter
inequality. No barrier, stationary point or trial sign is an input. -/
theorem maximum (hr : r ∈ Icc 0 R) : b.A r < 499 / Real.sqrt 104279 := by
  obtain ⟨x, hx, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr q.radius.le) q.A_cont
  obtain ⟨hy,hp,ht⟩ := q.stationary hx hm
  obtain ⟨hf,hg,he,ha⟩ := q.identities hy
  apply lt_of_le_of_lt (hm hr)
  refine maximum_A_bound (ψ := psi (4*b.z x)) (q.positive x hy).1
    (q.regular_h hx) hp hf hg ?_ ?_ ?_
  · rw [mul_add,mul_one,he]
    rfl
  · rw [he]
    linarith only [ht, ha]
  · intro hu
    exact ⟨q.pressure_barrier hy hu, (valid (4*b.z x)
      ⟨mul_nonneg (by norm_num) (q.positive x hy).1.le,hu⟩).2.2.2⟩

theorem ceiling (hr : r ∈ Icc 0 R) : 104279*(b.A r)^2 ≤ 499^2 := by
  have hp : 0 ≤ b.A r := by
    rcases hr.1.eq_or_lt with he | hy
    · rw [← he]
      simp [A,h,t,f,z,P]
    · exact (add_pos (q.regular_h hr) (q.regular_t ⟨hy,hr.2⟩)).le
  have hh := pow_le_pow_left₀ hp (q.maximum hr).le 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hh
  linarith only [hh]

end Regular

end Profile
end KerrGaps.Pressure
end
