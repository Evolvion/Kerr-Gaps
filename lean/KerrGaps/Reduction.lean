import KerrGaps.Axial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Differential reduction of the stellar and axial equations

The original independent variable is x = log r. Write J = DH with D = d/dx.
One-sided derivatives allow different local energy densities on the two
sides of a jump. We work where h and the regular mode H are positive.
-/

noncomputable section
namespace KerrGaps.Reduction

open Set Filter Topology

/-- The four fields that have common interface values. -/
structure Fields where
  z : ℝ → ℝ
  P : ℝ → ℝ
  H : ℝ → ℝ
  J : ℝ → ℝ

namespace Fields

variable (f : Fields)

def h (x : ℝ) : ℝ := Real.sqrt (1 - 2*f.z x)
def t (x : ℝ) : ℝ := (f.z x + f.P x) / f.h x
def A (x : ℝ) : ℝ := f.h x + f.t x
def g (x : ℝ) : ℝ := (f.z x + f.P x) / (f.h x)^2
def alpha (E x : ℝ) : ℝ := (E + f.P x) / (f.h x)^2
def y (x : ℝ) : ℝ := f.J x / f.H x
def b (σ x : ℝ) : ℝ := f.h x * (f.y x + 2*σ) - (1+σ)*f.A x

end Fields

/-- Local TOV and linear axial equations on a phase, with the density E at x.
The equations are in the original radial coordinate x = log r. -/
structure Phase (f : Fields) (σ L E : ℝ) (S : Set ℝ) (x : ℝ) : Prop where
  regular : 0 < 1 - 2*f.z x
  mode : 0 < f.H x
  Dz : HasDerivWithinAt f.z (E-f.z x) S x
  DP : HasDerivWithinAt f.P (2*f.P x - (E+f.P x)*f.g x) S x
  DH : HasDerivWithinAt f.H (f.J x) S x
  DJ : HasDerivWithinAt f.J ((1+f.alpha E x)*f.J x +
    ((L-4*f.z x)/(f.h x)^2 + 2*σ*f.alpha E x)*f.H x) S x

variable {f : Fields} {σ L E x : ℝ} {S : Set ℝ}

theorem Phase.h_pos (p : Phase f σ L E S x) : 0 < f.h x :=
  Real.sqrt_pos.mpr p.regular

theorem Phase.h_sq (p : Phase f σ L E S x) : (f.h x)^2 = 1 - 2*f.z x :=
  Real.sq_sqrt p.regular.le

theorem Phase.pressure (p : Phase f σ L E S x) :
    (f.A x)^2 - (f.t x)^2 = 1 + 2*f.P x := by
  have ht : f.h x * f.t x = f.z x + f.P x := mul_div_cancel₀ _ p.h_pos.ne'
  unfold Fields.A
  linear_combination p.h_sq + 2 * ht

theorem Phase.Dh (p : Phase f σ L E S x) :
    HasDerivWithinAt f.h ((f.z x-E)/f.h x) S x := by
  have hd := ((p.Dz.const_mul 2).const_sub 1).sqrt p.regular.ne'
  unfold Fields.h
  convert hd using 1
  ring

private theorem geometry_algebra {h z : ℝ} (hh : 0 < h) (hz : h^2 = 1-2*z)
    (E P : ℝ) :
    (z-E)/h + (((E-z)+(2*P-(E+P)*((z+P)/h^2)))*h - (z+P)*((z-E)/h))/h^2 =
      -Axial.delta (h+(z+P)/h) ((z+P)/h)/h := by
  rw [show z = (1-h^2)/2 by linarith only [hz]]
  unfold Axial.delta
  field_simp
  ring

/-- Differentiating h + (z+P)/h eliminates E. -/
theorem Phase.DA (p : Phase f σ L E S x) :
    HasDerivWithinAt f.A (-Axial.delta (f.A x) (f.t x) / f.h x) S x := by
  have ht := (p.Dz.fun_add p.DP).fun_div p.Dh p.h_pos.ne'
  convert p.Dh.fun_add ht using 1
  · rfl
  · exact (geometry_algebra p.h_pos p.h_sq E (f.P x)).symm

theorem Phase.Dy (p : Phase f σ L E S x) :
    HasDerivWithinAt f.y ((1+f.alpha E x)*f.y x + (L-4*f.z x)/(f.h x)^2 +
      2*σ*f.alpha E x - (f.y x)^2) S x := by
  have hH := p.mode.ne'
  unfold Fields.y
  convert p.DJ.fun_div p.DH hH using 1
  field_simp
  ring

private theorem slope_algebra {h z : ℝ} (hh : 0 < h) (hz : h^2 = 1-2*z)
    (hσ : σ^2 = 1) (E P L y : ℝ) :
    let t := (z+P)/h
    let a := (E+P)/h^2
    (z-E)/h * (y+2*σ) +
      h*((1+a)*y+(L-4*z)/h^2+2*σ*a-y^2) -
        (1+σ)*(-Axial.delta (h+t) t / h) =
      Axial.rate σ (L-1+σ) (h+t) (h*(y+2*σ)-(1+σ)*(h+t)) t / h := by
  intro t a
  have hw : h * ((z-E)/h * (y+2*σ) + h*((1+a)*y+(L-4*z)/h^2+2*σ*a-y^2)) =
      h*t*(y+2*σ) + h^2*(y-y^2) + L-2+2*h^2 := by
    unfold t a
    field_simp
    linear_combination -2 * hz
  apply mul_left_cancel₀ hh.ne'
  rw [mul_sub, hw, mul_left_comm h (1+σ),
    mul_div_cancel₀ (-Axial.delta (h+t) t) hh.ne',
    mul_div_cancel₀ (Axial.rate σ (L-1+σ) (h+t) (h*(y+2*σ)-(1+σ)*(h+t)) t) hh.ne']
  unfold Axial.delta Axial.rate
  linear_combination -(t-h)^2 * hσ

/-- The density term in Dy cancels the one in Dh, for both signs of σ. -/
theorem Phase.Db (p : Phase f σ L E S x) (hσ : σ^2 = 1) :
    HasDerivWithinAt (f.b σ)
      (Axial.rate σ (L-1+σ) (f.A x) (f.b σ x) (f.t x) / f.h x) S x := by
  have hw := p.Dh.fun_mul (p.Dy.add_const (2*σ))
  convert hw.fun_sub (p.DA.const_mul (1+σ)) using 1
  · rfl
  · exact (slope_algebra p.h_pos p.h_sq hσ E (f.P x) L (f.y x)).symm

/-- The clock is τ = log(r ζ / ρ₀), with l = log ζ and c = log ρ₀. -/
def clock (l : ℝ → ℝ) (c x : ℝ) : ℝ := x + l x - c

theorem Phase.clock_rate (p : Phase f σ L E S x) {l : ℝ → ℝ}
    (hl : HasDerivAt l (f.g x) x) (c : ℝ) :
    HasDerivAt (clock l c) (f.A x / f.h x) x := by
  have hh := p.h_pos
  unfold clock
  convert ((hasDerivAt_id' x).fun_add hl).sub_const c using 1
  unfold Fields.A Fields.t Fields.g
  field_simp

variable {u : ℝ → ℝ} {T : Set ℝ} {τ : ℝ}

/-- A continuous local inverse of the physical clock has the prescribed rate. -/
theorem Phase.inverse_clock (p : Phase f σ L E S (u τ)) {l : ℝ → ℝ} {c : ℝ}
    (hl : HasDerivAt l (f.g (u τ)) (u τ)) (ha : 0 < f.A (u τ))
    (hc : ContinuousAt u τ) (hinv : ∀ᶠ v in 𝓝 τ, clock l c (u v) = v) :
    HasDerivAt u (f.h (u τ) / f.A (u τ)) τ := by
  have hd := HasDerivAt.of_local_left_inverse hc (p.clock_rate hl c)
    (div_pos ha p.h_pos).ne' hinv
  rwa [inv_div] at hd

/-- The coupled equations in logarithmic time τ, on an arbitrary phase. -/
theorem Phase.evolution (p : Phase f σ L E S (u τ)) (hσ : σ^2 = 1)
    (hu : HasDerivWithinAt u (f.h (u τ) / f.A (u τ)) T τ) (hm : MapsTo u T S) :
    HasDerivWithinAt (f.A ∘ u)
      (-Axial.delta (f.A (u τ)) (f.t (u τ)) / f.A (u τ)) T τ ∧
    HasDerivWithinAt (f.b σ ∘ u)
      (Axial.rate σ (L-1+σ) (f.A (u τ)) (f.b σ (u τ)) (f.t (u τ)) / f.A (u τ)) T τ := by
  have cancel (a : ℝ) : a/f.h (u τ) * (f.h (u τ)/f.A (u τ)) = a/f.A (u τ) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ p.h_pos.ne']
  have h₁ := p.DA.comp τ hu hm
  have h₂ := (p.Db hσ).comp τ hu hm
  rw [cancel] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The two densities can differ. The fields z, P, H and J share their values
at the interface, and both one-sided derivatives give the same projected rates. -/
theorem jump_derivatives {E₁ E₂ : ℝ} (hσ : σ^2 = 1)
    (p₁ : Phase f σ L E₁ (Iic x) x) (p₂ : Phase f σ L E₂ (Ici x) x) :
    HasDerivAt f.A (-Axial.delta (f.A x) (f.t x) / f.h x) x ∧
    HasDerivAt (f.b σ) (Axial.rate σ (L-1+σ) (f.A x) (f.b σ x) (f.t x) / f.h x) x := by
  have h₁ := p₁.DA.union p₂.DA
  have h₂ := (p₁.Db hσ).union (p₂.Db hσ)
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- In particular, even a finite density drop at the surface leaves the
input and both comparison variables continuous. -/
theorem jump_continuity {E₁ E₂ : ℝ} (hσ : σ^2 = 1)
    (p₁ : Phase f σ L E₁ (Iic x) x) (p₂ : Phase f σ L E₂ (Ici x) x) :
    ContinuousAt f.A x ∧ ContinuousAt f.t x ∧ ContinuousAt (f.b σ) x := by
  obtain ⟨ha, hb⟩ := jump_derivatives hσ p₁ p₂
  have hh := p₁.Dh.continuousWithinAt.union p₂.Dh.continuousWithinAt
  rw [Iic_union_Ici, continuousWithinAt_univ] at hh
  have ht : f.t = f.A - f.h := by
    funext w
    simp [Fields.A]
  exact ⟨ha.continuousAt, ht.symm ▸ (ha.continuousAt.sub hh), hb.continuousAt⟩

/-- The projected equations in τ hold at a density jump as two-sided derivatives. -/
theorem jump_evolution {E₁ E₂ : ℝ} {l : ℝ → ℝ} {c : ℝ} (hσ : σ^2 = 1)
    (p₁ : Phase f σ L E₁ (Iic (u τ)) (u τ)) (p₂ : Phase f σ L E₂ (Ici (u τ)) (u τ))
    (hl : HasDerivAt l (f.g (u τ)) (u τ)) (ha : 0 < f.A (u τ))
    (hc : ContinuousAt u τ) (hinv : ∀ᶠ v in 𝓝 τ, clock l c (u v) = v) :
    HasDerivAt (f.A ∘ u) (-Axial.delta (f.A (u τ)) (f.t (u τ)) / f.A (u τ)) τ ∧
    HasDerivAt (f.b σ ∘ u)
      (Axial.rate σ (L-1+σ) (f.A (u τ)) (f.b σ (u τ)) (f.t (u τ)) / f.A (u τ)) τ := by
  have hu := p₁.inverse_clock hl ha hc hinv
  have cancel (a : ℝ) : a/f.h (u τ) * (f.h (u τ)/f.A (u τ)) = a/f.A (u τ) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ p₁.h_pos.ne']
  obtain ⟨h₁, h₂⟩ := jump_derivatives hσ p₁ p₂
  simpa only [cancel] using And.intro (h₁.comp τ hu) (h₂.comp τ hu)

/-- In the dragging problem w is the relative angular velocity and U = r³ j Dw.
This substitution sets H = r² w and J = DH. -/
def rotating (z P r j w U : ℝ → ℝ) : Fields where
  z := z
  P := P
  H x := (r x)^2 * w x
  J x := (r x)^2 * (2*w x + U x / ((r x)^3 * j x))

/-- Hartle's flux equation D U = 4 α r³ j w with D j = −α j gives the axial
equation at L = 2 and σ = 1. No density derivative occurs. -/
theorem hartle_phase {z P r j w U : ℝ → ℝ} {a : ℝ}
    (hreg : 0 < 1-2*z x) (hr : 0 < r x) (hj : 0 < j x) (hw : 0 < w x)
    (ha : a = (E+P x)/(1-2*z x))
    (hz : HasDerivWithinAt z (E-z x) S x)
    (hp : HasDerivWithinAt P (2*P x-(E+P x)*((z x+P x)/(1-2*z x))) S x)
    (dr : HasDerivWithinAt r (r x) S x) (dj : HasDerivWithinAt j (-a*j x) S x)
    (dw : HasDerivWithinAt w (U x / ((r x)^3*j x)) S x)
    (du : HasDerivWithinAt U (4*a*(r x)^3*j x*w x) S x) :
    Phase (rotating z P r j w U) 1 2 E S x := by
  have hk : HasDerivWithinAt (fun v => (r v)^3 * j v) ((3-a)*((r x)^3*j x)) S x := by
    convert (dr.fun_pow 3).fun_mul dj using 1
    norm_num
    ring
  have dv : HasDerivWithinAt (fun v => U v/((r v)^3*j v))
      (4*a*w x+(a-3)*(U x/((r x)^3*j x))) S x := by
    convert du.fun_div hk (by positivity) using 1
    field_simp
    ring
  refine ⟨hreg, mul_pos (pow_pos hr 2) hw, hz, ?_, ?_, ?_⟩
  · simp only [Fields.g, Fields.h, rotating, Real.sq_sqrt hreg.le]
    exact hp
  · change HasDerivWithinAt (fun v => (r v)^2 * w v)
      ((r x)^2 * (2*w x + U x/((r x)^3*j x))) S x
    convert (dr.fun_pow 2).fun_mul dw using 1
    norm_num
    ring
  · simp only [Fields.alpha, Fields.h, rotating, Real.sq_sqrt hreg.le, ← ha]
    rw [show (2-4*z x)/(1-2*z x) = 2 from
      (div_eq_iff hreg.ne').mpr (by ring)]
    convert (dr.fun_pow 2).fun_mul ((dw.const_mul 2).fun_add dv) using 1
    norm_num
    ring

end KerrGaps.Reduction
