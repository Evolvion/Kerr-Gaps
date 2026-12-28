import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Legendre basis for the decaying quadrupole

We use ξ = 1/q > 1. The normalized exterior functions below are
exactly those obtained by differentiating the real Q₂ on that interval.
-/

noncomputable section
namespace KerrGaps.Legendre

def logRatio (z : ℝ) : ℝ := Real.log ((z+1)/(z-1))
def Q (z : ℝ) : ℝ := (3*z^2-1)/4*logRatio z - 3*z/2
def Q₁ (z : ℝ) : ℝ := 3*z/2*logRatio z - (3*z^2-1)/(2*(z^2-1))-3/2
def Q₂ (z : ℝ) : ℝ := 3/2*logRatio z - 3*z/(z^2-1)+2*z/(z^2-1)^2

def Ve (q : ℝ) : ℝ := -2*((1-q)/(1+q))*Q₁ (1/q)/(q/(1+q))^4
def He (q : ℝ) : ℝ := ((1-q)/(1+q))*((1/q)^2-1)*Q₂ (1/q)/(q/(1+q))^3

variable {z q : ℝ}

theorem log_derivative (hz : 1 < z) : HasDerivAt logRatio (-2/(z^2-1)) z := by
  have hp : 0 < z+1 := by linarith
  have hm := sub_pos.mpr hz
  have h := hasDerivAt_id' z
  have hd := ((h.add_const 1).fun_div (h.sub_const 1) hm.ne').log (div_pos hp hm).ne'
  unfold logRatio
  convert hd using 1
  rw [show z^2-1 = (z+1)*(z-1) by ring]
  field_simp
  ring

theorem first_derivative (hz : 1 < z) : HasDerivAt Q (Q₁ z) z := by
  have hi := hasDerivAt_id' z
  have hp := ((((hi.fun_pow 2).const_mul 3).sub_const 1).div_const 4).fun_mul (log_derivative hz)
  unfold Q Q₁
  convert hp.fun_sub ((hi.const_mul 3).div_const 2) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hd : 0 < z^2-1 := by nlinarith
  field_simp
  ring

theorem second_derivative (hz : 1 < z) : HasDerivAt Q₁ (Q₂ z) z := by
  have hd : 0 < z^2-1 := by nlinarith
  have hi := hasDerivAt_id' z
  have h₂ := hi.fun_pow 2
  have hp := ((hi.const_mul 3).div_const 2).fun_mul (log_derivative hz)
  have he := ((h₂.const_mul 3).sub_const 1).fun_div ((h₂.sub_const 1).const_mul 2)
    (show 2*(z^2-1) ≠ 0 by positivity)
  unfold Q₁ Q₂
  convert (hp.fun_sub he).sub_const (3/2) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem basis (hq : 0 < q) (hu : q < 1) :
    Ve q = -2*((1-q)/(1+q))*deriv Q (1/q)/(q/(1+q))^4 ∧
    He q = ((1-q)/(1+q))*((1/q)^2-1)*deriv (deriv Q) (1/q)/(q/(1+q))^3 := by
  have hz : 1 < 1/q := (lt_div_iff₀ hq).mpr (by linarith)
  have he : deriv Q =ᶠ[nhds (1/q)] Q₁ := by
    filter_upwards [lt_mem_nhds hz] with x hx using (first_derivative hx).deriv
  rw [(first_derivative hz).deriv, he.deriv_eq, (second_derivative hz).deriv]
  exact ⟨rfl, rfl⟩

def oddLog (q : ℝ) : ℝ := Real.log (1+q) - Real.log (1-q)
def rem₃ (q : ℝ) : ℝ := (oddLog q - 2*q)/(2*q^3)
def rem₅ (q : ℝ) : ℝ := (oddLog q - 2*q - 2*q^3/3)/(2*q^5)

theorem log_inv (hq : 0 < q) (hu : q < 1) : logRatio (1/q) = oddLog q := by
  have hm := sub_pos.mpr hu
  unfold logRatio oddLog
  rw [← Real.log_div (by positivity) hm.ne']
  congr 1
  rw [show 1/q-1 = (1-q)/q by field_simp]
  field_simp

theorem Ve_formula (hq : 0 < q) (hu : q < 1) :
    Ve q = (1+q)^2 * (2-(1-q^2)*(6*rem₅ q)) := by
  have hf : 0 < 1-q^2 := by nlinarith
  unfold Ve Q₁ rem₅
  rw [log_inv hq hu, show (1/q)^2-1 = (1-q^2)/q^2 by field_simp]
  field_simp
  ring

theorem He_formula (hq : 0 < q) (hu : q < 1) :
    He q = (1+q) * (2-(1-q^2)*(3*(rem₃ q-rem₅ q))) := by
  have hf : 0 < 1-q^2 := by nlinarith
  unfold He Q₂ rem₃ rem₅
  rw [log_inv hq hu, show (1/q)^2-1 = (1-q^2)/q^2 by field_simp]
  field_simp
  ring

end KerrGaps.Legendre
end
