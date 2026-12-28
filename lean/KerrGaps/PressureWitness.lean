import KerrGaps.Orthant

/-!
# The degree-80 pressure witness

A single common denominator lets the kernel check integer arithmetic.
The recurrence proposes the coefficients. Correctness is checked
separately by evaluating the two full residuals built from the list.
-/

namespace KerrGaps.Pressure.Certificate

open Orthant

/-- Least common multiple of the denominators of the 81 coefficients.
The proof only requires it to be strictly positive. -/
def scale : ℤ :=
  214790847280326878621213933826157622931140351571589787627009994182176569691467850377010319361821142401083624128208411300497572283717707455140438136872334356138339021406271983680192080638791018213009501481476326640845521835943100004591432838907394398120231926441192626953125

def dot : List ℤ → List ℤ → ℤ
  | a::l, b::r => a*b + dot l r
  | _, _ => 0

def squareTerm (xs : List ℤ) := dot xs xs.reverse

/-- Clear twice the recurrence in Appendix A. With the new coefficient
set to zero, the relevant square coefficients use the tail and full list. -/
def build : ℕ → List ℤ
  | 0 => [3*scale]
  | k+1 =>
    let p := build k
    let j : ℤ := k+1
    let b := (2*j+4)*squareTerm p.tail + (2*j+6)*scale*p.getLastD 0 -
      (j-1)*squareTerm p
    p ++ [-b/((8*j+12)*scale)]

def witness := build 80

def diff : List ℤ → List ℤ
  | [] => []
  | _::r => add r (0 :: diff r)

def D (p : List ℤ) :=
  add (mul [0,2,-1] (mul (add p [-scale]) (diff p)))
    (mul [2] (mul p (add p [-3*scale,2*scale])))

def J (p : List ℤ) :=
  add (mul [8*scale,-4*scale] p)
    (mul [0,-1] (mul (add p [scale]) (add p [scale])))

/-- The first coordinate is a numerator and the second a positive
denominator. For a lower bound, multiply a negative tail by u_b and
a positive tail by zero. In endpoint mode multiply both by u_b. -/
def bound (lower : Bool) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | a::r =>
    let (b,d) := bound lower r
    let m := if lower then min 0 b else b
    (a*(104279*d)+102758*m,104279*d)

theorem scale_pos : 0 < scale := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem order : witness.length = 81 ∧ witness.head? = some (3*scale) := by
  decide +kernel

theorem cancels : ((D witness).take 81).all (· == 0) = true := by
  decide +kernel

theorem psi_lower : 0 < (bound true (add witness [-scale])).1 := by
  decide +kernel

theorem D_lower : 0 ≤ (bound true (D witness)).1 := by
  decide +kernel

theorem J_lower : 0 < (bound false (J witness)).1 := by
  decide +kernel

theorem J_decreases : 0 < (bound true (mul [-1] (diff (J witness)))).1 := by
  decide +kernel

end KerrGaps.Pressure.Certificate
