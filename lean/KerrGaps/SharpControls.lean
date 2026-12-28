import KerrGaps.Spin

/-!
# Finite coefficient tests for the uniform quadrupole level

The seven rows below are the ones in sharp_inner.py. Three are independent
of T. The remaining two are evaluated at T=0 and T=N. Each row uses five
Bernstein controls on two adjacent half intervals in Z.
-/

noncomputable section
namespace KerrGaps.Sharp

open Spin

structure Row where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ

namespace Row

def eval (r : Row) (Z : ℝ) : ℝ := r.c₀ + r.c₁*Z + r.c₂*Z^2

def combine (x y : Row) (u v : ℝ) : Row :=
  ⟨u*x.c₀ + v*y.c₀, u*x.c₁ + v*y.c₁, u*x.c₂ + v*y.c₂⟩

theorem eval_combine (x y : Row) (u v Z : ℝ) :
    (x.combine y u v).eval Z = u*x.eval Z + v*y.eval Z := by
  unfold eval combine
  ring

/-- All five exact Bernstein controls exceed the prescribed lower bound. -/
def Pass (r : Row) (w d : ℝ) : Prop :=
  let u := r.c₁*w/4
  let v := r.c₂*w^2/4
  d < r.c₀ ∧ d < r.c₀+u ∧ d < r.c₀+2*u+v ∧
    d < r.c₀+3*u+2*v ∧ d < r.c₀+4*u+4*v

theorem lower {r : Row} {w d Z : ℝ} (p : r.Pass w d)
    (hz : 0 < Z) (hw : Z ≤ w) : d < r.eval Z := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := p
  exact split_quadratic_lower (hz.trans_le hw) hz.le hw h₀ h₁ h₂ h₃ h₄

end Row

/-- Fixed A, values and derivatives on the uniform reference, and the
five coefficients of the comparison polynomial at A. -/
structure Slice where
  A : ℝ
  B : ℝ
  Q : ℝ
  B' : ℝ
  Q' : ℝ
  L : ℝ
  m : ℝ
  k : ℝ
  p : ℝ
  g : ℝ

namespace Slice

variable (d : Slice)

def s : ℝ := d.A+1
def a : ℝ := d.s/2
def N : ℝ := d.s^2
def width : ℝ := (14-4*d.A)/5 - d.B

def P (Z T : ℝ) : ℝ := level d.Q d.L d.m d.k d.p d.g Z (d.N-T)
def Pb (Z T : ℝ) : ℝ := levelB d.L d.m d.p d.g Z (d.N-T)
def PT (Z : ℝ) : ℝ := levelT d.k d.p d.g Z
def PA (Z T : ℝ) : ℝ :=
  levelA d.A d.B' d.Q' (15/8) (3/20) Z (d.N-T) (d.Pb Z T) (d.PT Z)

def D (Z : ℝ) : ℝ := Dstar d.A d.a d.B d.Q d.N d.L d.m (15/8) Z
def G (Z : ℝ) : ℝ := Gstar d.A d.a d.B d.Q d.L d.m d.k d.p d.g (3/20) Z
def J (Z T : ℝ) : ℝ := Jminus d.A (d.B+Z) T (d.P Z T) (d.PT Z)
def r₂ (Z T : ℝ) : ℝ := R₂ d.A T (d.PA Z T) (d.PT Z)
def r₁ (Z T : ℝ) : ℝ := R₁ d.A (d.B+Z) T (d.P Z T) (d.Pb Z T)
def margin (Z T : ℝ) : ℝ := -(d.a+d.A-1)*d.r₂ Z T - d.r₁ Z T
def residual (t Z T : ℝ) : ℝ :=
  rate d.A t (d.B+Z) T (d.P Z T) (d.PA Z T) (d.Pb Z T) (d.PT Z)

/-! ## Exact power coefficients, in ascending order in Z -/

def grow : Row :=
  ⟨(d.A-2+2*d.B)*d.k + d.Q/d.a^2 - u₀ d.A d.a d.B + coreFlow d.A*(3/20),
   -4*d.p + 2*d.k + d.L/d.a^2 - u₁ d.A d.a d.B,
   (-d.A-6-2*d.B)*d.g + d.p + d.m/d.a^2 - u₂ d.a⟩

def mixed : Row :=
  let d₀ := (d.A-4)*d.L - 2*d.Q + J₁ d.A d.a d.B d.N - coreFlow d.A*(15/8)
  let d₁ := (2*d.A-2+2*d.B)*d.m - d.L + J₂ d.A d.a d.N
  ⟨8*d₀ + d.N^2*d.grow.c₀, 8*d₁ + d.N*d₀ + d.N^2*d.grow.c₁,
   d.N*d₁ + d.N^2*d.grow.c₂⟩

def jrow : Row :=
  ⟨(4+8*d.A^2+4*d.A*d.B-d.B^2)/24-d.Q+d.N*d.k,
   (4*d.A-2*d.B)/24-d.L+d.N*d.p, -1/24-d.m+d.N*d.g⟩

def row₂ (T : ℝ) : Row :=
  let X := d.N-T
  let h₁ := d.L-d.p*X
  let h₂ := d.m-d.g*X
  ⟨-(2*d.A+T)/3+2*(d.Q'-(3/20)*X-d.B'*h₁-2*d.s*d.k)-4*d.k,
   2*(15/8)-4*(d.s+1)*d.p-4*d.B'*h₂, -4*(d.s+1)*d.g⟩

def row₁ (T : ℝ) : Row :=
  let X := d.N-T
  let h₀ := d.Q-d.k*X
  let h₁ := d.L-d.p*X
  let h₂ := d.m-d.g*X
  ⟨-4*h₀+4*d.B*h₁+(4*d.A^2+4+2*d.A*T)/3, 8*d.B*h₂, 4*h₂⟩

def negRow (T : ℝ) : Row := (d.row₂ T).combine (d.row₁ T) (-1) 0
def marginRow (T : ℝ) : Row :=
  (d.row₂ T).combine (d.row₁ T) (-(d.a+d.A-1)) (-1)

theorem grow_eval (Z : ℝ) : d.grow.eval Z = d.G Z := by
  unfold Row.eval grow G Gstar
  ring

theorem mixed_eval (Z : ℝ) :
    d.mixed.eval Z = (8+d.N*Z)*d.D Z + d.N^2*d.G Z := by
  rw [← d.grow_eval]
  unfold Row.eval mixed D Dstar
  ring

theorem jrow_eval (Z T : ℝ) : d.jrow.eval Z = d.J Z T := by
  unfold Row.eval jrow J Jminus P PT level levelT
  ring

theorem row₂_eval (Z T : ℝ) : (d.row₂ T).eval Z = d.r₂ Z T := by
  unfold Row.eval row₂ r₂ R₂ PA Pb PT levelA levelB levelT s
  ring

theorem row₁_eval (Z T : ℝ) : (d.row₁ T).eval Z = d.r₁ Z T := by
  unfold Row.eval row₁ r₁ R₁ P Pb level levelB
  ring

theorem negRow_eval (Z T : ℝ) : (d.negRow T).eval Z = -d.r₂ Z T := by
  rw [negRow, Row.eval_combine, d.row₂_eval, neg_one_mul, zero_mul, add_zero]

theorem marginRow_eval (Z T : ℝ) : (d.marginRow T).eval Z = d.margin Z T := by
  rw [marginRow, Row.eval_combine, d.row₂_eval, d.row₁_eval, neg_one_mul]
  exact (sub_eq_add_neg _ _).symm

/-! ## Interpolation between T=0 and T=N -/

theorem affine₂ (Z T : ℝ) :
    d.N*d.r₂ Z T = (d.N-T)*d.r₂ Z 0 + T*d.r₂ Z d.N := by
  unfold r₂ R₂ PA Pb PT levelA levelB
  ring

theorem affine₁ (Z T : ℝ) :
    d.N*d.r₁ Z T = (d.N-T)*d.r₁ Z 0 + T*d.r₁ Z d.N := by
  unfold r₁ R₁ P Pb level levelB
  ring

theorem affine_margin (Z T : ℝ) :
    d.N*d.margin Z T = (d.N-T)*d.margin Z 0 + T*d.margin Z d.N := by
  unfold margin
  linear_combination -(d.a+d.A-1) * d.affine₂ Z T - d.affine₁ Z T

private theorem between {N T c f₀ f₁ f : ℝ} (hT : 0 < T) (hN : T < N)
    (ha : N*f = (N-T)*f₀ + T*f₁) (h₀ : c < f₀) (h₁ : c < f₁) :
    c < f := by
  apply lt_of_mul_lt_mul_left _ (hT.trans hN).le
  linarith only [ha, mul_lt_mul_of_pos_left h₀ (sub_pos.mpr hN),
    mul_lt_mul_of_pos_left h₁ hT]

/-- These seven rows comprise 35 scalar inequalities at each A.
SharpGridTransfer verifies all controls for the uniform reference. -/
structure Controls (d : Slice) : Prop where
  G : d.grow.Pass d.width (13/100)
  DG : d.mixed.Pass d.width (390/100)
  J : d.jrow.Pass d.width (90/100)
  departure : ∀ T : ℝ, T = 0 ∨ T = d.N →
    (d.negRow T).Pass d.width (190/100) ∧ (d.marginRow T).Pass d.width (17/100)

theorem departure_bounds (c : d.Controls) {Z T : ℝ}
    (hZ : 0 < Z) (hw : Z ≤ d.width) (hT : 0 < T) (hN : T < d.N) :
    190/100 < -d.r₂ Z T ∧ 17/100 < d.margin Z T := by
  have ends (U : ℝ) (hU : U = 0 ∨ U = d.N) :
      190/100 < -d.r₂ Z U ∧ 17/100 < d.margin Z U := by
    obtain ⟨h₂, h₁⟩ := c.departure U hU
    rw [← d.negRow_eval, ← d.marginRow_eval]
    exact ⟨Row.lower h₂ hZ hw, Row.lower h₁ hZ hw⟩
  obtain ⟨h₂₀, h₁₀⟩ := ends 0 (Or.inl rfl)
  obtain ⟨h₂N, h₁N⟩ := ends d.N (Or.inr rfl)
  exact ⟨between hT hN (by linarith only [d.affine₂ Z T]) h₂₀ h₂N,
    between hT hN (d.affine_margin Z T) h₁₀ h₁N⟩

theorem strict_rate (c : d.Controls)
    (hB : coreFlow d.A*d.B' = 2-(d.A+2)*d.B-d.B^2)
    (hQ : coreFlow d.A*d.Q' = -(6+2*d.B)*d.Q + source d.A d.a d.B d.N)
    {t Z T : ℝ} (ht : 0 < t) (hlo : d.A-1 ≤ t) (hhi : t ≤ d.a)
    (hT : 0 < T) (hZ : 0 < Z) (hw : Z ≤ d.width)
    (hc : d.N/8*Z < d.N/T-1) :
    (d.a-t)*(17/100) < d.residual t Z T ∧ 0 < d.residual t Z T := by
  have hN : 0 < d.N := by
    have hs : 0 < d.s := by unfold a at hhi; linarith only [ht,hhi]
    exact pow_pos hs 2
  have hX := (joint_constraint hN hT hZ hc).1
  have hTn : T < d.N := sub_pos.mp (lt_trans (by positivity) hX)
  obtain ⟨h₂, h₁⟩ := d.departure_bounds c hZ hw hT hTn
  have hG := Row.lower c.G hZ hw
  have hDG := Row.lower c.DG hZ hw
  have hJ := Row.lower c.J hZ hw
  rw [d.grow_eval] at hG
  rw [d.mixed_eval] at hDG
  rw [d.jrow_eval Z T] at hJ
  exact uniform_core_rate (L := d.L) (m := d.m) (k := d.k) (p := d.p) (g := d.g)
    (a := d.a) (N := d.N) rfl rfl hB hQ ht hlo hhi hT hZ hc hG hDG hJ h₂ h₁

end Slice
end KerrGaps.Sharp
