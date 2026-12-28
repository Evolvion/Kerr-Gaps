import KerrGaps.SharpModel
import KerrGaps.SharpError

/-!
# Error transport from the singular endpoint

The first estimate is for the dipole. In the quadrupole estimate its
error per x is retained as a variable throughout the polynomial.
-/

noncomputable section
namespace KerrGaps.Sharp.Tube

open Set Enclosure

abbrev domain := Ico (5/3 : ℝ) 3

def Bhat (c : Reference) := approx c.B₀ bList
def Qhat (c : Reference) := approx (central c) qList
def bError (c : Reference) (A : ℝ) := c.B A - Bhat c A
def qError (c : Reference) (A : ℝ) := c.Q A - Qhat c A
def bRate (c : Reference) (A : ℝ) := c.B' A - deriv bList A
def qRate (c : Reference) (A : ℝ) := c.Q' A - deriv qList A

variable (c : Reference) {A : ℝ}

theorem point (h : A ∈ domain) : corner.Has (coord A) :=
  corner_has (coord_range h).1.le (coord_range h).2

theorem interior (h : A ∈ domain) : A ∈ Ioo (1 : ℝ) 3 :=
  ⟨by linarith only [h.1],h.2⟩

theorem ref_b (h : A ∈ domain) : 1/3 < c.B A ∧ c.B A < 5/8 := by
  have ha := interior h
  obtain ⟨hl,hu,_⟩ := Coupling.reference_bounds (s := A+1) (by linarith only [ha.1])
    (by linarith only [ha.2]) c.pos c.root (c.floor _ ha) (c.decreasing _ ha) (c.coupling_eq ha)
  exact ⟨hl,hu⟩

theorem b_limits (h : A ∈ domain) : 0 ≤ Bhat c A ∧ Bhat c A ≤ 1 := by
  have hp := bound c zero_offset (point h) b_range
  norm_num only [scale, Int.cast_zero, Int.cast_ofNat, zero_div, div_self (by norm_num :
    (1000000000000000000000000000000 : ℝ) ≠ 0)] at hp
  exact hp

theorem q_limits (h : A ∈ domain) : 0 ≤ Qhat c A ∧ Qhat c A ≤ 13 := by
  have hp := bound c zero_offset (point h) q_range
  norm_num [scale] at hp
  exact hp

theorem b_identity (h : A ∈ domain) :
    Spin.coreFlow A * bRate c A + (A+2+c.B A+Bhat c A)*bError c A =
      -coord A * ΔB.val (env c A 0) := by
  simp only [ΔB, B, Expr.plus, Expr.times, Expr.minus]
  norm_num [OfNat.ofNat, Expr.val, b₀, x, bx, b, env]
  have he := c.eqB A (interior h)
  unfold Spin.coreFlow at he
  unfold Spin.coreFlow bRate bError Bhat deriv approx coord
  linear_combination he - c.root

theorem b_res (h : A ∈ domain) :
    |Spin.coreFlow A * bRate c A + (A+2+c.B A+Bhat c A)*bError c A| ≤
      2*(1/10^22)*coord A := by
  have hp := bound c zero_offset (point h) b_residual
  norm_num [scale] at hp
  rw [b_identity c h, abs_mul, abs_neg, abs_of_pos (coord_range h).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith only [hp.1,hp.2]))
    (coord_range h).1.le

theorem b_error (h : A ∈ domain) : |bError c A| ≤ (1/10^22)*coord A := by
  refine singular_error (bError c) (bRate c) (1/10^22) (by norm_num) ⟨1,?_⟩ ?_ ?_ h
  · intro a ha
    obtain ⟨bl,bu⟩ := ref_b c ha
    obtain ⟨pl,pu⟩ := b_limits c ha
    rw [abs_le, bError]
    constructor <;> linarith
  · intro a ha
    exact ((c.db a (interior ha)).sub (derivative_approx c.B₀ bList a)).hasDerivWithinAt
  · intro a ha
    exact ⟨_,by linarith only [ha.1,(ref_b c ha).1,(b_limits c ha).1], b_res c ha⟩

theorem s_identity {A : ℝ} (h : 1 < A) (u : ℝ) :
    3*Spin.source A ((A+1)/2) u ((A+1)^2) =
      let t := coord A
      224+t*(-872+t*(1264+t*(-800+192*t))) +
      (72+t*(-216+t*(208-64*t)))*u + (5+t*(-10+4*t))*u^2 := by
  have hp : 0 < A+1 := by linarith
  unfold Spin.source coord
  dsimp only
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem q_identity (h : A ∈ domain) (z : ℝ) (hz : bError c A = coord A*z) :
    3*(Spin.coreFlow A * qRate c A + (6+2*c.B A)*qError c A) =
      -coord A * ΔQ.val (env c A z) := by
  have he := congrArg (fun y : ℝ => 3*y) (c.eqQ A h)
  simp only [ΔQ, line, square, s₀, s₁, s₂, Q, B, Expr.plus, Expr.times, Expr.minus, Expr.neg]
  norm_num [OfNat.ofNat, Expr.val, b₀, q₀, x, qx, b, q, η, env]
  rw [mul_add, s_identity (interior h).1] at he
  unfold bError at hz
  have be : c.B A = Bhat c A + coord A*z := by linarith only [hz]
  rw [be] at he ⊢
  unfold Spin.coreFlow at he
  unfold Spin.coreFlow qRate qError Qhat deriv
  simp only [Bhat, approx, coord] at he ⊢
  linear_combination he - central_eq c

theorem q_res (h : A ∈ domain) :
    |Spin.coreFlow A * qRate c A + (6+2*c.B A)*qError c A| ≤
      2*(1/10^20)*coord A := by
  have ht := (coord_range h).1
  let z := bError c A / coord A
  have hz : |z| ≤ 1/10^22 := by
    unfold z
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact b_error c h
  have hp := bound c hz (point h) q_residual
  norm_num [scale] at hp
  have hr := congrArg (fun y : ℝ => |y|) (q_identity c h z (mul_div_cancel₀ _ ht.ne').symm)
  simp only [abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hr
  have hv : |ΔQ.val (env c A z)| ≤ 6/10^20 := by
    rw [abs_le]
    constructor <;> linarith only [hp.1,hp.2]
  linarith only [hr, mul_le_mul_of_nonneg_left hv ht.le]

def Bounded (c : Reference) : Prop :=
  ∃ M : ℝ, ∀ A ∈ domain, |c.Q A| ≤ M

theorem q_error (finite : Bounded c) (h : A ∈ domain) :
    |qError c A| ≤ (1/10^20)*coord A := by
  obtain ⟨M,hm⟩ := finite
  refine singular_error (qError c) (qRate c) (1/10^20) (by norm_num) ⟨M+13,?_⟩ ?_ ?_ h
  · intro a ha
    obtain ⟨bl,bu⟩ := abs_le.mp (hm a ha)
    obtain ⟨pl,pu⟩ := q_limits c ha
    rw [abs_le, qError]
    constructor <;> linarith
  · intro a ha
    exact (c.dq a ha).sub (derivative_approx (central c) qList a).hasDerivWithinAt
  · intro a ha
    exact ⟨_,by linarith only [(ref_b c ha).1], q_res c ha⟩

end KerrGaps.Sharp.Tube
