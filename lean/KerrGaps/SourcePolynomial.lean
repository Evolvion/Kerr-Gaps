import KerrGaps.Orthant

/-!
# Integer form of the quadrupole sources

The two tables are the joint and bare rows of Sections V D and V E.
The exterior arguments supplied to the polynomial include the factor δ.
-/

namespace KerrGaps.Source

open Orthant Orthant.Expr

inductive Level | joint | bare

structure Row where
  a₀ : ℤ
  b₀ : ℤ
  d₀ : ℤ
  a₁ : ℤ
  b₁ : ℤ
  d₁ : ℤ
  a₂ : ℤ
  b₂ : ℤ
  a₃ : ℤ

def row : Level → Fin 5 → Row
  | .joint, 0 => ⟨6, -24, 528, -6, -320, -384, 48, 224, -32⟩
  | .joint, 1 => ⟨6, 24, 624, -18, -448, -480, 80, 352, -64⟩
  | .joint, 2 => ⟨-3, 60, 144, -10, -216, -288, 48, 192, -32⟩
  | .joint, 3 => ⟨12, 0, -48, -32, 40, -48, 6, 64, -16⟩
  | .joint, 4 => ⟨12, -48, 48, -20, 56, 48, 2, -64, 16⟩
  | .bare, 0 => ⟨0, 0, 72, 2, -56, 0, 6, 0, 0⟩
  | .bare, 1 => ⟨0, 0, 72, 2, -40, 0, 2, 0, 0⟩
  | .bare, 2 => ⟨0, 0, 48, -1, -12, -96, 2, 24, 0⟩
  | .bare, 3 => ⟨0, 0, 24, 4, -16, -72, -8, 56, -6⟩
  | .bare, 4 => ⟨0, 0, 24, 4, -32, -24, -4, 40, -2⟩

namespace Poly

def N (w : Row) (C a x t : Expr) : Expr :=
  let y := 6*t-x
  let y2 := y*y
  let yv := y*t
  let vv := t*t
  let r₀ := lit w.a₀*y2 + lit w.b₀*yv + lit w.d₀*vv
  let r₁ := lit w.a₁*y2 + lit w.b₁*yv + lit w.d₁*vv
  let r₂ := lit w.a₂*y2 + lit w.b₂*yv
  a*a*a*r₀ + C*(a*a*r₁ + C*(a*r₂ + C*lit w.a₃*y2))

def E (C K r w x t : Expr) : Expr :=
  4*C*x*w + 16*K*t*(2*w+r) - 8*C*t*(w-r)

def e₀ (C a K r w x t L H : Expr) : Expr :=
  -(E C K r w x t)*L + 2*x*(w+r)*(4*K*L-a*H)

def e₁ (C a K r w x t L H : Expr) : Expr :=
  -(E C K r w x t)*r*r*H + 2*x*(w+r)*(-K*L*w*w+r*r*(-2*K*L+(3*a-7*C)*H))

def pref (j : Level) (C a x : Expr) : Expr :=
  match j with
  | .joint => 15*a*a*a*x
  | .bare => 5*C*a*a*x

def P₀ (j : Level) (C a K r w x t L H e : Expr) : Expr :=
  8*K*e*(w*N (row j 0) C a x t + r*N (row j 1) C a x t) +
  pref j C a x * e₀ C a K r w x t L H

def P₁ (j : Level) (C a K r w x t L H e : Expr) : Expr :=
  8*K*e*(w*w*(w+r)*N (row j 2) C a x t +
    r*r*(w*N (row j 3) C a x t + r*N (row j 4) C a x t)) +
  pref j C a x * e₁ C a K r w x t L H

/-- Only the pressure estimate uses the constant upper endpoint for θ. -/
inductive End | zero | weighted | pressure

def test (i : End) (n d r w p q : Expr) : Expr :=
  match i with
  | .zero => p
  | .weighted => 2*n*n*d*d*r*r*p + (9*d*d-14*n*n)*(d+n)*(d+n)*q
  | .pressure => 2*w*w*p + 15*q

def check (j : Level) (i : End) (n d r w x t L H e : Expr) : Expr :=
  let C := 2*n*d
  let a := (d+n)*(d+n)
  let K := (d-n)*(d-n)
  test i n d r w (P₀ j C a K r w x t L H e) (P₁ j C a K r w x t L H e)

structure Sector where
  kind : Level
  top : ℤ
  base : ℤ
  slope : ℤ
  scale : ℤ
  denom : ℤ
  maxL : ℤ
  maxH : ℤ

def trial (B : Sector) (i : End) (L H : ℤ) : Expr :=
  let n := lit B.top*s
  let d := lit B.base*(1+s)
  let r := 10000*n+10001*d*u
  let w := 10000*d*(1+u)
  let x := (4*lit B.scale*d-lit B.slope*n)*v
  let t := lit B.scale*d*(1+v)
  check B.kind i n d r w x t (lit L) (lit H) (lit B.denom)

def joint : Sector := ⟨.joint, 442, 625, 14, 5, 8000, 216, 135⟩
def outer : Sector := ⟨.bare, 501, 1000, 14, 5, 4000000, 509832, 318645⟩
def energy : Sector := ⟨.bare, 463, 1000, 14, 5, 4000, 688, 625⟩
def low : Sector := ⟨.bare, 681, 1000, 14069, 5000, 10000000, 360675, 234549⟩


/-- In the inner sector the fourth power has a nonzero derivative.
Here z/h = β−17/25, C/a = c, r/w = ρ, x/t = X and L,H
are one thousand times the exterior values before multiplication by δ. -/
def lifted (i : End) (n d r w x t L H : Expr) : Expr :=
  let C := 2*n*d
  let a := (d+n)*(d+n)
  let K := (d-n)*(d-n)
  let z := 25*n-17*d
  let h := 25*d
  let den := 10000*h*h*h*h
  let j := 63*h*h*h*h+1600000*z*z*z*z
  let D := 800000000*C*z*z*z*n*(d-n)*(d+n)*a*a*(w*w-2*r*r)*x*x
  let p := P₀ .bare C a K r w x t (j*L) (j*H) (1000*den)
  let q := P₁ .bare C a K r w x t (j*L) (j*H) (1000*den)
  test i n d r w ((w-r)*p-D*L) ((w-r)*q-D*r*r*H)

/-- j=0,1,2,3 select the four equal subintervals of (ρ−β)/(1−β). -/
def highTrial (j : ℤ) (i : End) (L H : ℤ) : Expr :=
  let n := 680000+707107*s
  let d := 1000000*(1+s)
  let r := 4*n+(d-n)*lit j+(4*n+(d-n)*(lit j+1))*u
  let w := 4*d*(1+u)
  let x := 7500*d+(20000*d-14069*n)*v
  let t := 5000*d*(1+v)
  lifted i n d r w x t (lit L) (lit H)

end Poly
end KerrGaps.Source
