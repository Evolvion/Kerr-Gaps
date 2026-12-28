import KerrGaps.Reduction
import KerrGaps.Spin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Projection of Hartle's quadrupole equation

Write x = log r, D = d/dx. The dipole in Reduction.Fields has H = r² ϖ.
We first remove the homogeneous solution, then isolate the density term in
D(h² B₂) and show that the derivative of the additive correction cancels it.
The final equations use the rates of the paper divided by h.
-/

noncomputable section
namespace KerrGaps.Projection

open Set

def m₀ (a : ℝ) : ℝ := 2*a/3
def n₀ (η : ℝ) : ℝ := η^2/6

/-- Inhomogeneous terms per unit NΩ in the two Hartle equations. -/
def forceH (g s a η : ℝ) : ℝ :=
  g*(m₀ a+n₀ η) + (m₀ a-n₀ η)/(2*s)
def forceV (g a η : ℝ) : ℝ := (1+g)*(m₀ a+n₀ η)

def raw (a η g U t₂ B : ℝ) : ℝ :=
  (2*a-2*t₂-2-2*η)*B + (1+g-U*g)*(m₀ a+n₀ η) + t₂/2*(m₀ a-n₀ η)

def F (A t T : ℝ) : ℝ := (2*A+T)*(A-t)/3 + T/(6*t)
def tide (A t T : ℝ) : ℝ := 4*t^2 + A*T - T^2/t^2
def drag (A t W : ℝ) : ℝ := (A+4*(A-t))*W - W^2 - 4*(A-t)^2
def LQ (A t T W : ℝ) : ℝ := 2*A+4*(A-t)-2*W-T/t^2
def SQ (A t T W : ℝ) : ℝ :=
  A*(W^2-4*(A-t)^2-4)/6 + 4*t/3 + T*(W^2-4*(A-t)^2+2)/12 +
    T*(4-4*A^2+8*A*W-W^2)/(24*t^2)

/-- The source in the spin comparison uses b = W − 2A. -/
theorem source_eq (A t T W : ℝ) :
    SQ A t T W = Spin.source A t (W-2*A) T := by
  unfold SQ Spin.source
  ring

structure Fields where
  d : Reduction.Fields
  r : ℝ → ℝ
  j : ℝ → ℝ
  he : ℝ → ℝ
  ve : ℝ → ℝ
  h₂ : ℝ → ℝ
  v₂ : ℝ → ℝ

namespace Fields

variable (f : Fields)

def sp (x : ℝ) : ℝ := f.d.z x + f.d.P x
def qp (E x : ℝ) : ℝ := (E+3*f.d.P x) / f.sp x
def η (x : ℝ) : ℝ := f.d.y x - 2
def N (x : ℝ) : ℝ := (f.j x * f.d.H x / f.r x)^2
def U (x : ℝ) : ℝ := f.ve x / f.he x
def t₂ (x : ℝ) : ℝ := -f.U x / f.sp x
def B₂ (x : ℝ) : ℝ := (f.v₂ x - f.U x * f.h₂ x) / f.N x
def T (x : ℝ) : ℝ := 2*f.d.h x * (f.d.t x)^2 * f.t₂ x
def W (x : ℝ) : ℝ := f.d.h x * (4+f.η x)
def Qp (x : ℝ) : ℝ := (f.d.h x)^2 * f.B₂ x + F (f.d.A x) (f.d.t x) (f.T x)

theorem T_eq (x : ℝ) : f.T x = -2*f.d.t x*f.U x := by
  unfold T t₂ Reduction.Fields.t sp
  by_cases hh : f.d.h x = 0
  · simp [hh]
  by_cases hs : f.d.z x + f.d.P x = 0
  · simp [hs]
  field_simp

theorem W_eq (x : ℝ) : f.W x = f.d.b 1 x + 2*f.d.A x := by
  unfold W η Reduction.Fields.b
  ring

end Fields

/-- One-sided input equations. E occurs only as a local value. -/
structure Hartle (f : Fields) (E : ℝ) (S : Set ℝ) (x : ℝ) : Prop where
  dipole : Reduction.Phase f.d 1 2 E S x
  active : 0 < f.sp x
  radius : 0 < f.r x
  metric : 0 < f.j x
  homogeneous : 0 < f.he x
  Dr : HasDerivWithinAt f.r (f.r x) S x
  Dj : HasDerivWithinAt f.j (-f.d.alpha E x * f.j x) S x
  Dhe : HasDerivWithinAt f.he ((f.qp E x-2-2*f.d.g x)*f.he x - 2*f.ve x/f.sp x) S x
  Dve : HasDerivWithinAt f.ve (-2*f.d.g x*f.he x) S x
  Dh₂ : HasDerivWithinAt f.h₂ ((f.qp E x-2-2*f.d.g x)*f.h₂ x - 2*f.v₂ x/f.sp x +
    f.N x * forceH (f.d.g x) (f.sp x) (f.d.alpha E x) (f.η x)) S x
  Dv₂ : HasDerivWithinAt f.v₂ (-2*f.d.g x*f.h₂ x +
    f.N x * forceV (f.d.g x) (f.d.alpha E x) (f.η x)) S x

variable {f : Fields} {E x : ℝ} {S : Set ℝ}

theorem Hartle.t_pos (p : Hartle f E S x) : 0 < f.d.t x :=
  div_pos p.active p.dipole.h_pos

theorem Hartle.N_pos (p : Hartle f E S x) : 0 < f.N x :=
  pow_pos (div_pos (mul_pos p.metric p.dipole.mode) p.radius) 2

/-- Adding any homogeneous multiple leaves the forced projection unchanged. -/
theorem Hartle.homogeneous_shift (p : Hartle f E S x) (c : ℝ) :
    (f.v₂ x+c*f.ve x - f.U x*(f.h₂ x+c*f.he x))/f.N x = f.B₂ x := by
  have hh := p.homogeneous.ne'
  unfold Fields.B₂ Fields.U
  congr 1
  field_simp
  ring

theorem Hartle.Dloghe (p : Hartle f E S x) :
    HasDerivWithinAt (fun v => Real.log (f.he v))
      (f.qp E x - 2 - 2*f.d.g x + 2*f.t₂ x) S x := by
  have hh := p.homogeneous.ne'
  have hs := p.active.ne'
  convert p.Dhe.log hh using 1
  unfold Fields.t₂ Fields.U
  field_simp
  ring

theorem Hartle.DN (p : Hartle f E S x) :
    HasDerivWithinAt f.N ((2-2*f.d.alpha E x+2*f.η x)*f.N x) S x := by
  have hr := p.radius.ne'
  have hh := p.dipole.mode.ne'
  unfold Fields.N Fields.η Reduction.Fields.y
  convert (((p.Dj.fun_mul p.dipole.DH).fun_div p.Dr hr).fun_pow 2) using 1
  norm_num
  field_simp
  ring

theorem Hartle.DU (p : Hartle f E S x) :
    HasDerivWithinAt f.U (-2*f.d.g x - (f.qp E x-2-2*f.d.g x)*f.U x +
      2*(f.U x)^2/f.sp x) S x := by
  have hh := p.homogeneous.ne'
  have hs := p.active.ne'
  unfold Fields.U
  convert p.Dve.fun_div p.Dhe hh using 1
  field_simp
  ring

private theorem raw_algebra {s N : ℝ} (hs : 0 < s) (hn : 0 < N)
    (a η g q U H V : ℝ) :
    ((-2*g*H + N*forceV g a η -
      ((-2*g-(q-2-2*g)*U+2*U^2/s)*H +
        U*((q-2-2*g)*H - 2*V/s + N*forceH g s a η)))*N -
      (V-U*H)*((2-2*a+2*η)*N))/N^2 =
    raw a η g U (-U/s) ((V-U*H)/N) := by
  unfold raw forceV forceH
  field_simp
  ring

/-- The evolution of B₂ no longer depends on the amplitude of the homogeneous
solution. The explicit local density term still appears through alpha. -/
theorem Hartle.DB₂ (p : Hartle f E S x) :
    HasDerivWithinAt f.B₂
      (raw (f.d.alpha E x) (f.η x) (f.d.g x) (f.U x) (f.t₂ x) (f.B₂ x)) S x := by
  have hd := (p.Dv₂.fun_sub (p.DU.fun_mul p.Dh₂)).fun_div p.DN p.N_pos.ne'
  convert hd using 1
  · rfl
  · exact (raw_algebra p.active p.N_pos (f.d.alpha E x) (f.η x) (f.d.g x)
      (f.qp E x) (f.U x) (f.h₂ x) (f.v₂ x)).symm

theorem Hartle.sp_eq (p : Hartle f E S x) :
    f.sp x = f.d.h x * f.d.t x := (mul_div_cancel₀ _ p.dipole.h_pos.ne').symm

theorem Hartle.g_eq (p : Hartle f E S x) :
    f.d.g x = f.d.t x / f.d.h x := by
  have hh := p.dipole.h_pos
  unfold Reduction.Fields.g Reduction.Fields.t
  field_simp

theorem Hartle.Dh (p : Hartle f E S x) :
    HasDerivWithinAt f.d.h (f.d.t x - f.d.alpha E x * f.d.h x) S x := by
  have hh := p.dipole.h_pos
  convert p.dipole.Dh using 1
  unfold Reduction.Fields.t Reduction.Fields.alpha
  field_simp
  ring

theorem Hartle.Dt_split (p : Hartle f E S x) :
    HasDerivWithinAt f.d.t (-Axial.delta (f.d.A x) (f.d.t x) / f.d.h x -
      (f.d.t x - f.d.alpha E x * f.d.h x)) S x := by
  convert p.dipole.DA.fun_sub p.Dh using 1
  funext v
  simp [Reduction.Fields.A]

private theorem t_algebra {h z P : ℝ} (hh : 0 < h) (hz : h^2 = 1-2*z)
    (hs : 0 < z+P) (E : ℝ) :
    -Axial.delta (h+(z+P)/h) ((z+P)/h) / h - ((z+P)/h - (E+P)/h^2 * h) =
    (z+P)/h * ((E+3*P)/(z+P)-1-(z+P)/h^2) := by
  unfold Axial.delta
  field_simp
  linear_combination h^2 * hz

theorem Hartle.Dt (p : Hartle f E S x) :
    HasDerivWithinAt f.d.t (f.d.t x*(f.qp E x-1-f.d.g x)) S x := by
  convert p.Dt_split using 1
  exact (t_algebra p.dipole.h_pos p.dipole.h_sq
    (show 0 < f.d.z x + f.d.P x from p.active) E).symm

private theorem tide_algebra {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (q U : ℝ) :
    -2*(t*(q-1-t/h))*U + (-2*t)*(-2*(t/h)-(q-2-2*(t/h))*U+2*U^2/(h*t)) =
    tide (h+t) t (-2*t*U) / h := by
  unfold tide
  field_simp
  ring

/-- The electric flux evolves independently of the local value of qₚ. -/
theorem Hartle.DT (p : Hartle f E S x) :
    HasDerivWithinAt f.T (tide (f.d.A x) (f.d.t x) (f.T x) / f.d.h x) S x := by
  convert (p.Dt.const_mul (-2)).fun_mul p.DU using 1
  · exact funext f.T_eq
  · rw [f.T_eq, p.g_eq, p.sp_eq]
    exact (tide_algebra p.dipole.h_pos p.t_pos (f.qp E x) (f.U x)).symm

/-- The dipole equation in terms of W = b + 2A. -/
theorem Hartle.DW (p : Hartle f E S x) :
    HasDerivWithinAt f.W (drag (f.d.A x) (f.d.t x) (f.W x) / f.d.h x) S x := by
  convert (p.dipole.Db (by norm_num)).fun_add (p.dipole.DA.const_mul 2) using 1
  · exact funext f.W_eq
  · rw [f.W_eq]
    unfold drag Axial.rate Axial.delta
    ring

/-- The coefficient of alpha in D(h² B₂) is h times this expression. -/
def densityCoeff (A t T : ℝ) : ℝ := (2*A+T)/3 + T/(6*t^2)

/-- Density-independent part of h D(h² B₂) apart from the linear term. -/
def forcing (A t T W : ℝ) : ℝ :=
  (W-4*(A-t))^2 * ((2*A+T)/12 - T/(24*t^2))

private theorem weighted_algebra {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (a η U B : ℝ) :
    let W := h*(4+η)
    let T := -2*t*U
    2*h*(t-a*h)*B + h^2 * raw a η (t/h) U (-U/(h*t)) B =
      (LQ (h+t) t T W * (h^2*B) + forcing (h+t) t T W)/h +
        a*h*densityCoeff (h+t) t T := by
  intro W T
  unfold W T raw m₀ n₀ LQ forcing densityCoeff
  field_simp
  ring

theorem Hartle.Dweighted (p : Hartle f E S x) :
    HasDerivWithinAt (fun v => (f.d.h v)^2 * f.B₂ v)
      ((LQ (f.d.A x) (f.d.t x) (f.T x) (f.W x) * ((f.d.h x)^2 * f.B₂ x) +
        forcing (f.d.A x) (f.d.t x) (f.T x) (f.W x)) / f.d.h x +
        f.d.alpha E x * f.d.h x * densityCoeff (f.d.A x) (f.d.t x) (f.T x)) S x := by
  convert (p.Dh.fun_pow 2).fun_mul p.DB₂ using 1
  norm_num
  unfold Fields.t₂
  rw [f.T_eq, p.g_eq, p.sp_eq]
  exact (weighted_algebra p.dipole.h_pos p.t_pos (f.d.alpha E x) (f.η x)
    (f.U x) (f.B₂ x)).symm

/-- Density-independent part of h DF. -/
def correction (A t T : ℝ) : ℝ :=
  -Axial.delta A t * (2*(A-t)/3 - T/(6*t^2)) +
    tide A t T * ((A-t)/3 + 1/(6*t)) + (A-t)*t*densityCoeff A t T

private theorem correction_algebra {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (a T : ℝ) :
    let A := h+t
    let dA := -Axial.delta A t / h
    let dT := tide A t T / h
    let dh := t-a*h
    ((2*dA+dT)*h + (2*A+T)*dh)/3 + (dT*(6*t)-T*(6*(dA-dh)))/(6*t)^2 =
      correction A t T / h - a*h*densityCoeff A t T := by
  intro A dA dT dh
  unfold dA dT dh correction densityCoeff A
  field_simp
  ring

/-- The derivative of the added term contains precisely the opposite
coefficient of alpha. -/
theorem Hartle.DF (p : Hartle f E S x) :
    HasDerivWithinAt (fun v => F (f.d.A v) (f.d.t v) (f.T v))
      (correction (f.d.A x) (f.d.t x) (f.T x) / f.d.h x -
       f.d.alpha E x * f.d.h x * densityCoeff (f.d.A x) (f.d.t x) (f.T x)) S x := by
  have h₁ := (((p.dipole.DA.const_mul 2).fun_add p.DT).fun_mul p.Dh).div_const 3
  have h₂ := p.DT.fun_div (p.Dt_split.const_mul 6) (mul_ne_zero (by norm_num) p.t_pos.ne')
  convert h₁.fun_add h₂ using 1
  · funext v
    simp [F, Reduction.Fields.A]
  · exact (correction_algebra p.dipole.h_pos p.t_pos (f.d.alpha E x) (f.T x)).symm

/-- The surviving source after cancellation is the stated S_Q. -/
theorem source_identity {t : ℝ} (ht : 0 < t) (A T W : ℝ) :
    forcing A t T W + correction A t T = LQ A t T W * F A t T + SQ A t T W := by
  unfold forcing correction LQ F SQ densityCoeff Axial.delta tide
  field_simp
  ring

/-- Density-free spin evolution derived from the two metric pairs.
Multiplication by h gives the equation in the paper. -/
theorem Hartle.DQp (p : Hartle f E S x) :
    HasDerivWithinAt f.Qp
      ((LQ (f.d.A x) (f.d.t x) (f.T x) (f.W x) * f.Qp x +
        SQ (f.d.A x) (f.d.t x) (f.T x) (f.W x)) / f.d.h x) S x := by
  convert p.Dweighted.fun_add p.DF using 1
  · rfl
  · unfold Fields.Qp
    rw [← sub_eq_iff_eq_add'.mpr (source_identity p.t_pos (f.d.A x) (f.T x) (f.W x))]
    ring

/-- The same projected rate in the variables used by the comparison module. -/
theorem Hartle.DQp_spin (p : Hartle f E S x) :
    HasDerivWithinAt f.Qp
      ((Spin.source (f.d.A x) (f.d.t x) (f.d.b 1 x) (f.T x) +
        (2*f.d.A x - 4*f.d.t x - 2*f.d.b 1 x - f.T x/(f.d.t x)^2)*f.Qp x)
        / f.d.h x) S x := by
  convert p.DQp using 1
  rw [source_eq, f.W_eq, add_sub_cancel_right]
  unfold LQ
  ring

/-- The four projected equations after changing from log r to τ.
The inverse clock rate is derived in Reduction.Phase.inverse_clock. -/
theorem Hartle.flow {u : ℝ → ℝ} {R : Set ℝ} {τ : ℝ}
    (p : Hartle f E S (u τ))
    (hu : HasDerivWithinAt u (f.d.h (u τ) / f.d.A (u τ)) R τ) (hm : MapsTo u R S) :
    let v := u τ
    let A := f.d.A v
    let t := f.d.t v
    let T := f.T v
    let W := f.W v
    HasDerivWithinAt (f.d.A ∘ u) (-Axial.delta A t/A) R τ ∧
    HasDerivWithinAt (f.T ∘ u) (tide A t T/A) R τ ∧
    HasDerivWithinAt (f.W ∘ u) (drag A t W/A) R τ ∧
    HasDerivWithinAt (f.Qp ∘ u) ((LQ A t T W * f.Qp v + SQ A t T W)/A) R τ := by
  intro v A t T W
  have changeTime {Y : ℝ → ℝ} {a : ℝ}
      (hd : HasDerivWithinAt Y (a/f.d.h v) S v) :
      HasDerivWithinAt (Y ∘ u) (a/A) R τ := by
    have h := hd.comp τ hu hm
    rw [← mul_div_assoc, div_mul_cancel₀ _ p.dipole.h_pos.ne'] at h
    exact h
  exact ⟨changeTime p.dipole.DA, changeTime p.DT, changeTime p.DW, changeTime p.DQp⟩

/-- The jump in the logarithmic derivative of the homogeneous metric mode
is exactly the jump of E divided by z + P. -/
theorem jump_loghe {E₁ E₂ : ℝ} (p₁ : Hartle f E₁ (Iic x) x) (p₂ : Hartle f E₂ (Ici x) x) :
    derivWithin (fun v => Real.log (f.he v)) (Ici x) x -
      derivWithin (fun v => Real.log (f.he v)) (Iic x) x = (E₂-E₁)/f.sp x := by
  rw [p₂.Dloghe.derivWithin (uniqueDiffWithinAt_Ici _),
    p₁.Dloghe.derivWithin (uniqueDiffWithinAt_Iic _)]
  unfold Fields.qp
  ring

/-- Matched metric and rotation data yield two-sided projected derivatives
even at a surface density drop. The one-sided densities need not agree. -/
theorem jump_flow {E₁ E₂ : ℝ} (p₁ : Hartle f E₁ (Iic x) x) (p₂ : Hartle f E₂ (Ici x) x) :
    let h := f.d.h x
    let A := f.d.A x
    let t := f.d.t x
    let T := f.T x
    let W := f.W x
    HasDerivAt f.d.A (-Axial.delta A t/h) x ∧
    HasDerivAt f.T (tide A t T/h) x ∧
    HasDerivAt f.W (drag A t W/h) x ∧
    HasDerivAt f.Qp ((LQ A t T W * f.Qp x + SQ A t T W)/h) x := by
  intro h A t T W
  have join {Y : ℝ → ℝ} {a : ℝ} (hl : HasDerivWithinAt Y a (Iic x) x)
      (hr : HasDerivWithinAt Y a (Ici x) x) : HasDerivAt Y a x := by
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  exact ⟨join p₁.dipole.DA p₂.dipole.DA, join p₁.DT p₂.DT, join p₁.DW p₂.DW,
    join p₁.DQp p₂.DQp⟩

end KerrGaps.Projection
