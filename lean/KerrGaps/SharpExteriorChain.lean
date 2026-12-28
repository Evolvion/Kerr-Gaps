import KerrGaps.SharpExteriorPolynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chain rule for the normalized exterior level

D x r u du means that r times the right derivative of u at x equals du.
In the stellar application the scale r is H A.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Set Source

def D (x r : ℝ) (u : ℝ → ℝ) (du : ℝ) : Prop :=
  HasDerivWithinAt u (du/r) (Ici x) x

namespace D

variable {x r du dv : ℝ} {u v : ℝ → ℝ}

theorem right (hu : D x r u du) : HasDerivWithinAt u (du/r) (Ici x) x := hu

theorem of_right {d : ℝ} (hd : HasDerivWithinAt u d (Ici x) x) (h : d*r = du)
    (hr : 0 < r) : D x r u du := by
  rw [← h, D, mul_div_cancel_right₀ _ hr.ne']
  exact hd

theorem change_rate (hu : D x r u du) (h : du = dv) : D x r u dv := h ▸ hu

theorem const (a : ℝ) : D x r (fun _ => a) 0 := by
  rw [D, zero_div]
  exact hasDerivWithinAt_const x (Ici x) a

theorem add (hu : D x r u du) (hv : D x r v dv) :
    D x r (fun y => u y + v y) (du+dv) :=
  (hu.right.fun_add hv.right).congr_deriv (by ring)

theorem sub (hu : D x r u du) (hv : D x r v dv) :
    D x r (fun y => u y - v y) (du-dv) :=
  (hu.right.fun_sub hv.right).congr_deriv (by ring)

theorem mul (hu : D x r u du) (hv : D x r v dv) :
    D x r (fun y => u y*v y) (du*v x+u x*dv) :=
  (hu.right.fun_mul hv.right).congr_deriv (by ring)

theorem div (hu : D x r u du) (hv : D x r v dv) (hn : v x ≠ 0) :
    D x r (fun y => u y/v y) ((du*v x-u x*dv)/v x^2) :=
  (hu.right.fun_div hv.right hn).congr_deriv (by ring)

theorem scale (hu : D x r u du) (a : ℝ) : D x r (fun y => a*u y) (a*du) :=
  (hu.right.const_mul a).congr_deriv (by ring)

theorem over (hu : D x r u du) (a : ℝ) : D x r (fun y => u y/a) (du/a) :=
  (hu.right.div_const a).congr_deriv (by ring)

theorem sq (hu : D x r u du) : D x r (fun y => (u y)^2) (2*u x*du) := by
  apply (hu.right.fun_pow 2).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem comp {g : ℝ → ℝ} (hu : D x r u du) (hg : HasDerivAt g dv (u x)) :
    D x r (fun y => g (u y)) (dv*du) :=
  (hg.comp_hasDerivWithinAt x hu.right).congr_deriv (by ring)

variable {C U y L M : ℝ → ℝ} {dC dU dy dL dM : ℝ}
  (hc : D x r C dC) (hU : D x r U dU) (hy : D x r y dy)
  (hL : D x r L dL) (hM : D x r M dM)

theorem k (hc : D x r C dC) : D x r (fun z => K (C z)) (-2*dC) :=
  ((const 1).sub (hc.scale 2)).change_rate (by ring)

theorem static_level (hc : D x r C dC) (hU : D x r U dU) (hy : D x r y dy) :
    D x r (fun z => static (C z) (U z) (y z)) (dStatic (C x) (U x) (y x) dC dU dy) := by
  have ha := (((const 1).sub hc).scale 2).add ((hy.mul hc).mul ((const 1).add (hc.scale 2)))
  have hb := (hy.mul ((const 1).add hc)).sub (const 1)
  apply (((hc.k.sq.mul ha).over 3).add (((hU.sq.mul hc.k).mul hb).over 36)).change_rate
  unfold dStatic
  ring

theorem tide_level (hc : D x r C dC) (hU : D x r U dU) (hy : D x r y dy) :
    D x r (fun z => tide (C z) (U z) (y z)) (dTide (C x) (U x) (y x) dC dU dy) := by
  have hz := ((hc.k.scale 3).add hU).sq
  have hb := (((const 1).sub hc).scale 2).sub (hc.k.mul hy)
  apply ((((hc.k.mul hz).mul hc).mul hb).over 27).change_rate
  unfold dTide
  ring

theorem extra_level (hU : D x r U dU) (hy : D x r y dy)
    (hL : D x r L dL) (hM : D x r M dM) :
    D x r (fun z => extra (U z) (y z) (L z) (M z))
      (dExtra (U x) (y x) (L x) (M x) dU dy dL dM) := by
  apply (((hU.sq.scale 5).mul (hL.add (hy.mul hM))).over 288).change_rate
  unfold dExtra
  ring

theorem level (hc : D x r C dC) (hU : D x r U dU) (hy : D x r y dy)
    (hL : D x r L dL) (hM : D x r M dM) (j : Level) :
    D x r (fun z => R j (C z) (U z) (y z) (L z) (M z))
      (dR j (C x) (U x) (y x) (L x) (M x) dC dU dy dL dM) := by
  have he := (static_level hc hU hy).add (extra_level hU hy hL hM)
  cases j
  · exact he.add (tide_level hc hU hy)
  · exact he.add (const 0)

end D

end KerrGaps.Sharp.Exterior
