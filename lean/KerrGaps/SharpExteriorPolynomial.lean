import KerrGaps.SourceReal
import KerrGaps.Sharp

/-!
# Polynomial residual in the vacuum chart

Use H 𝒟 for the derivative, k=H², C=HV, U=H(W−4H)=CX and y=T/(2HV²).
The polynomial R below is k² times the exterior comparison level.
The variables L and M include the factor δ.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source

def K (C : ℝ) : ℝ := 1-2*C
def n (ρ : ℝ) : ℝ := 1-2*ρ^2

/-- Polynomial data in the chart, including H² times the W rate. -/
def w (C U : ℝ) : ℝ := 4*K C+U
def a (C ρ : ℝ) : ℝ := 1-C-C*ρ
def Wdot (C ρ U : ℝ) : ℝ :=
  (1-C + 4*a C ρ)*w C U - (w C U)^2 - 4*(a C ρ)^2

def Cdot (C ρ : ℝ) : ℝ := K C*C*n ρ
def Udot (C ρ U : ℝ) : ℝ := Wdot C ρ U + C*n ρ*(4*K C-U)
def ydot (C ρ θ : ℝ) : ℝ :=
  ρ^2*(2+(1-C)*θ-2*K C*θ^2-θ*(2-3*C)*n ρ)
def Ldot (C ρ L M : ℝ) : ℝ := n ρ*(2*M-(4-6*C)*L)
def Mdot (C ρ L M : ℝ) : ℝ := K C*n ρ*(2*L-M)

/-- H times the homogeneous coefficient L_Q and H³ times the source S_Q. -/
def ell (C ρ U θ : ℝ) : ℝ :=
  2*(1-C)+4*a C ρ-2*w C U-2*K C*θ
def sigma (C ρ U θ : ℝ) : ℝ :=
  (1-C)*((w C U)^2-4*(a C ρ)^2-4*K C)/6 + 4*ρ*C*K C/3 +
    2*θ*ρ^2*C^2*((w C U)^2-4*(a C ρ)^2+2*K C)/12 +
    2*θ*K C*(4*K C-4*(1-C)^2+8*(1-C)*w C U-(w C U)^2)/24

def static (C U y : ℝ) : ℝ :=
  (K C)^2*(2*(1-C)+y*C*(1+2*C))/3 + U^2*K C*(y*(1+C)-1)/36

def tide (C U y : ℝ) : ℝ :=
  K C*(3*K C+U)^2*C*(2*(1-C)-K C*y)/27

def extra (U y L M : ℝ) : ℝ := 5*U^2*(L+y*M)/288

def dStatic (C U y dC dU dy : ℝ) : ℝ :=
  let k := K C
  let dk := -2*dC
  (2*k*dk*(2*(1-C)+y*C*(1+2*C)) + k^2*(-2*dC +
    (dy*C+y*dC)*(1+2*C) + y*C*(2*dC)))/3 +
  ((2*U*dU*k+U^2*dk)*(y*(1+C)-1) + U^2*k*(dy*(1+C)+y*dC))/36

def dTide (C U y dC dU dy : ℝ) : ℝ :=
  let k := K C
  let dk := -2*dC
  let z := 3*k+U
  let dz := 3*dk+dU
  (((dk*z^2+k*(2*z*dz))*C+k*z^2*dC)*(2*(1-C)-k*y) +
    k*z^2*C*(-2*dC-(dk*y+k*dy)))/27

def dExtra (U y L M dU dy dL dM : ℝ) : ℝ :=
  (5*(2*U*dU)*(L+y*M) + 5*U^2*(dL + dy*M + y*dM))/288

def R (j : Level) (C U y L M : ℝ) : ℝ :=
  static C U y + extra U y L M + match j with
    | .bare => 0
    | .joint => tide C U y

def dR (j : Level) (C U y L M dC dU dy dL dM : ℝ) : ℝ :=
  dStatic C U y dC dU dy + dExtra U y L M dU dy dL dM + match j with
    | .bare => 0
    | .joint => dTide C U y dC dU dy

def multiplier (j : Level) (C : ℝ) : ℝ :=
  match j with
  | .bare => 1/288
  | .joint => C/864

def combined (j : Level) (C ρ X θ L M : ℝ) : ℝ :=
  P₀ j C ρ X L M + θ*P₁ j C ρ X L M

/-- Polynomial identity after the chain rule. -/
def residual (j : Level) (C ρ X θ L M : ℝ) : ℝ :=
  let U := C*X
  let y := ρ^2*θ
  K C*sigma C ρ U θ + (ell C ρ U θ - 4*C*n ρ)*R j C U y L M -
    dR j C U y L M (Cdot C ρ) (Udot C ρ U) (ydot C ρ θ) (Ldot C ρ L M) (Mdot C ρ L M)

set_option maxHeartbeats 3200000 in
theorem bare_polynomial (C ρ X θ L M : ℝ) :
    residual .bare C ρ X θ L M =
      C*(1-ρ)*multiplier .bare C*combined .bare C ρ X θ L M := by
  norm_num [residual, K, sigma, a, w, ell, n, R, dR, Cdot, Udot, Wdot, ydot, Ldot,
    Mdot, static, dStatic, extra, dExtra, multiplier, combined, P₀, P₁, pref, e₀, e₁, E, N, row]
  ring

set_option maxHeartbeats 3200000 in
theorem joint_polynomial (C ρ X θ L M : ℝ) :
    residual .joint C ρ X θ L M =
      C*(1-ρ)*multiplier .joint C*combined .joint C ρ X θ L M := by
  norm_num [residual, K, sigma, a, w, ell, n, R, dR, Cdot, Udot, Wdot, ydot, Ldot,
    Mdot, static, dStatic, extra, dExtra, tide, dTide, multiplier, combined, P₀,
    P₁, pref, e₀, e₁, E, N, row]
  ring

theorem polynomial (j : Level) (C ρ X θ L M : ℝ) :
    residual j C ρ X θ L M = C*(1-ρ)*multiplier j C*combined j C ρ X θ L M := by
  cases j
  · exact joint_polynomial C ρ X θ L M
  · exact bare_polynomial C ρ X θ L M

/-- If δ is allowed to vary, f is its derivative under H 𝒟. -/
theorem extra_correction (j : Level) (C ρ X θ Ve He δ f : ℝ) :
    let U := C*X
    let y := ρ^2*θ
    let L := δ*Ve
    let M := δ*He
    K C*sigma C ρ U θ + (ell C ρ U θ - 4*C*n ρ)*R j C U y L M -
      dR j C U y L M (Cdot C ρ) (Udot C ρ U) (ydot C ρ θ)
        (Ldot C ρ L M + f*Ve) (Mdot C ρ L M + f*He) =
      C*(1-ρ)*multiplier j C*combined j C ρ X θ L M - 5*U^2*f*(Ve+y*He)/288 := by
  dsimp only
  rw [← polynomial]
  unfold residual dR dExtra
  ring

theorem varying_correction (β ρ X θ Ve He : ℝ) :
    let C := compact β
    let f := (1-β)/(1+β)*(640*(β-17/25)^3)*β*n ρ
    C*(1-ρ)*multiplier .bare C*combined .bare C ρ X θ (Source.delta β*Ve)
      (Source.delta β*He) - 5*(C*X)^2*f*(Ve+ρ^2*θ*He)/288 =
    C/288*(inner₀ β ρ X Ve He + θ*inner₁ β ρ X Ve He) := by
  dsimp only [multiplier, combined, n, inner₀, inner₁, correction]
  ring

end KerrGaps.Sharp.Exterior
