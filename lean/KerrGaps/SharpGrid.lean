import KerrGaps.SharpWitness

/-!
# Thirty-five sign tests on the constant-density branch

Every row is rescaled by a positive factor. This removes division by a².
The width is multiplied by five. Expanding in x before bisection preserves
the cancellations between the reference values and their derivatives.
-/

namespace KerrGaps.Sharp.Grid

open Enclosure

inductive Key
  | A | B | Q | dB | dQ | L | m | k | p | g | a

abbrev E := Expr Key

def noisy (p : List Band) (r : ℤ) := Orthant.add p [Band.mk (-r) r]

def coeff : Key → List Band
  | .A => [Band.point 3, Band.point (-4)]
  | .a => [Band.point 2, Band.point (-2)]
  | .B => noisy (Tube.B.expand Tube.coeff) 100000000
  | .Q => noisy (Tube.Q.expand Tube.coeff) 10000000000
  | .dB => noisy (Orthant.mul [⟨-250000000000000000000000000000,-250000000000000000000000000000⟩]
      (Tube.coeff .bx)) 300000000
  | .dQ => noisy (Orthant.mul [⟨-250000000000000000000000000000,-250000000000000000000000000000⟩]
      (Tube.coeff .qx)) 30000000000
  | .L => [⟨3920740000000000000000000000000,3920750000000000000000000000000⟩,⟨-7500000000000000000000000000000,-7500000000000000000000000000000⟩]
  | .m => [⟨289620000000000000000000000000,289640000000000000000000000000⟩]
  | .k => [⟨694100000000000000000000000000,694110000000000000000000000000⟩,⟨-600000000000000000000000000000,-600000000000000000000000000000⟩]
  | .p => [⟨210370000000000000000000000000,210380000000000000000000000000⟩]
  | .g => [⟨42886000000000000000000000000,42887000000000000000000000000⟩]

def A : E := .atom .A
def a : E := .atom .a
def B : E := .atom .B
def Q : E := .atom .Q
def dB : E := .atom .dB
def dQ : E := .atom .dQ
def L : E := .atom .L
def m : E := .atom .m
def k : E := .atom .k
def p : E := .atom .p
def g : E := .atom .g
def s : E := A+1
def N : E := s*s
def f : E := a*(A-3)
def w : E := 14-4*A-5*B

structure Triple where
  z : E
  u : E
  v : E

def G : Triple :=
  let r := a*a
  let t := 2*A+B
  ⟨r*(120*(A-2+2*B)*k+18*f-10*(t*t-4*(A-a)*(A-a)+2))+
    120*Q-5*(4+8*A*A+4*A*B-B*B),
   r*(120*(-4*p+2*k)-20*t)+120*L-10*(2*A-B),
   r*(120*((-A-6-2*B)*g+p)-10)+120*m+5⟩

def DG : Triple :=
  let t := 2*A+B
  let d₀ := a*a*(120*((A-4)*L-2*Q)+40*A*t+20*N*t+40*(2*A-B)-225*f)
  let d₁ := a*a*(120*((2*A-2+2*B)*m-L)+20*A+10*N-20)
  ⟨8*d₀+N*N*G.z,8*d₁+N*d₀+N*N*G.u,N*d₁+N*N*G.v⟩

def J : Triple :=
  ⟨4+8*A*A+4*A*B-B*B+24*(N*k-Q),4*A-2*B+24*(N*p-L),-1+24*(N*g-m)⟩

def negR (T : E) : Triple :=
  let X := N-T
  ⟨20*(2*A+T)-120*(dQ-dB*(L-p*X)-2*s*k)+18*X+240*k,
   -225+240*((s+1)*p+dB*(m-g*X)), 240*(s+1)*g⟩

def margin (T : E) : Triple :=
  let X := N-T
  let r := a+A-1
  ⟨r*(negR T).z + 240*(Q-k*X-B*(L-p*X))-20*(4*A*A+4+2*A*T),
   r*(negR T).u-480*B*(m-g*X), r*(negR T).v-240*(m-g*X)⟩

/-- After clearing 100 the row is checked at the five Bernstein controls
for the two halves. Only the dependence on x is left to subdivide. -/
def tests (t : Triple) (bound : E) : List E :=
  let r := 100*t.z-bound
  let u := 5*w*t.u
  let v := w*w*t.v
  [r, r+u, r+2*u+v, r+3*u+2*v, r+4*u+4*v]

def pass (t : Triple) (bound : E) (depth : ℕ) :=
  (tests t bound).all (fun e => good (e.expand coeff) corner depth)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem check_G : pass G (13*120*a*a) 4 = true := by decide +kernel
theorem check_DG : pass DG (390*120*a*a) 8 = true := by decide +kernel
theorem check_J : pass J (90*24) 3 = true := by decide +kernel
theorem check_R_zero : pass (negR 0) (190*60) 0 = true := by decide +kernel
theorem check_R_top : pass (negR N) (190*60) 0 = true := by decide +kernel
theorem check_margin_zero : pass (margin 0) (17*60) 4 = true := by decide +kernel
theorem check_margin_top : pass (margin N) (17*60) 0 = true := by decide +kernel

end KerrGaps.Sharp.Grid
