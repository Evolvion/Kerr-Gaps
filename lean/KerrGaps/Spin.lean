import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin quadrupole comparison on the uniform core

These are pointwise implications for the comparison in the paper. The
five numerical tests are hypotheses. No floating-point values enter.
-/

noncomputable section

namespace KerrGaps.Spin

/-- The degree-two Bernstein representation on the unit interval. -/
def bernstein (a b c u : ℝ) : ℝ :=
  a * (1 - u)^2 + b * (2 * u * (1 - u)) + c * u^2

theorem bernstein_lower {a b c d u : ℝ}
    (ha : d < a) (hb : d < b) (hc : d < c)
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    d < bernstein a b c u := by
  rcases h₀.eq_or_lt with h | h
  · subst u
    simpa [bernstein] using ha
  have hw : 0 ≤ 2 * u * (1 - u) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h₁)
  calc
    d = d * (1 - u)^2 + d * (2 * u * (1 - u)) + d * u^2 := by ring
    _ < bernstein a b c u :=
      add_lt_add_of_le_of_lt
        (add_le_add (mul_le_mul_of_nonneg_right ha.le (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hb.le hw))
        (mul_lt_mul_of_pos_right hc (by positivity))

/-- Five controls suffice on the two halves of the interval [0,w]. -/
theorem split_quadratic_lower {c₀ c₁ c₂ w z d : ℝ}
    (hw : 0 < w) (hz : 0 ≤ z) (hzw : z ≤ w)
    (h₀ : d < c₀)
    (h₁ : d < c₀ + c₁*w/4)
    (h₂ : d < c₀ + 2*(c₁*w/4) + c₂*w^2/4)
    (h₃ : d < c₀ + 3*(c₁*w/4) + 2*(c₂*w^2/4))
    (h₄ : d < c₀ + 4*(c₁*w/4) + 4*(c₂*w^2/4)) :
    d < c₀ + c₁*z + c₂*z^2 := by
  rcases le_total (2*z) w with h | h
  · have hu₀ : 0 ≤ 2*z/w := by positivity
    have hu₁ : 2*z/w ≤ 1 := (div_le_iff₀ hw).mpr (by linarith)
    apply lt_of_lt_of_eq (bernstein_lower h₀ h₁ h₂ hu₀ hu₁)
    unfold bernstein
    field_simp
    ring
  · have hu₀ : 0 ≤ (2*z-w)/w := div_nonneg (sub_nonneg.mpr h) hw.le
    have hu₁ : (2*z-w)/w ≤ 1 := (div_le_iff₀ hw).mpr (by linarith)
    apply lt_of_lt_of_eq (bernstein_lower h₂ h₃ h₄ hu₀ hu₁)
    unfold bernstein
    field_simp
    ring

/-- Joint comparison of the tide and the dipole, solved for the tide deficit. -/
theorem joint_constraint {N T Z : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hZ : 0 < Z) (hc : N / 8 * Z < N / T - 1) :
    N^2 * Z / (8 + N*Z) < N - T ∧ N - T < N := by
  have h : 1 + N / 8 * Z < N / T := by linarith
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 8 + N*Z)).mpr
    linarith only [(lt_div_iff₀ hT).mp h]
  · linarith

/-- The first two interval tests imply a positive residual at the ceiling. -/
theorem ceiling_positive {N Z X D G : ℝ} (hN : 0 < N) (hZ : 0 < Z)
    (hX : N^2 * Z / (8 + N*Z) < X)
    (hG : 0 < G) (hDG : 0 < (8 + N*Z)*D + N^2*G) :
    0 < Z*D + X*G := by
  have hd : 0 < 8 + N*Z := by positivity
  have h₁ := mul_pos hZ hDG
  have h₂ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hX) hG
  have hp : 0 < (8 + N*Z) * (Z*D + X*G) := by
    linarith only [h₁, h₂]
  by_contra h
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt h))

/-- The projected source with W = 2A+b and h = A-t. -/
def source (A t b T : ℝ) : ℝ :=
  A*((2*A+b)^2 - 4*(A-t)^2 - 4)/6 + 4*t/3 +
    T*((2*A+b)^2 - 4*(A-t)^2 + 2)/12 +
    T*(4+8*A^2+4*A*b-b^2)/(24*t^2)

/-- Residual for a level P(A,b,T), with its three partial derivatives. -/
def rate (A t b T P PA Pb PT : ℝ) : ℝ :=
  source A t b T + (2*A-4*t-2*b-T/t^2)*P -
    (A^2-1-2*t^2)*PA - (2+(A-4*t)*b-b^2)*Pb - (4*t^2+A*T-T^2/t^2)*PT

/-! ## The level and the matching surface -/

def level (Q L m k p g Z X : ℝ) : ℝ :=
  Q + L*Z + m*Z^2 - (k + p*Z + g*Z^2)*X

def levelB (L m p g Z X : ℝ) : ℝ := L + 2*m*Z - (p + 2*g*Z)*X
def levelT (k p g Z : ℝ) : ℝ := k + p*Z + g*Z^2

/-- Partial derivative at fixed b,T, with Z=b-B and X=(A+1)²-T. -/
def levelA (A B' Q' L' k' Z X Pb PT : ℝ) : ℝ :=
  Q' + L'*Z - k'*X - B'*Pb - 2*(A+1)*PT

/-- At fixed A the exterior level has this form in u=W-4H and T. -/
def exteriorLevel (F₀ F₁ g₀ g u T : ℝ) : ℝ :=
  F₀ + F₁*T + (g₀ + g*T)*u^2

/-- Matching the reference value determines a continuous level for all b,T. -/
theorem join_identity {Q N F₀ F₁ g₀ g u : ℝ}
    (h : Q = exteriorLevel F₀ F₁ g₀ g u N) (Z X : ℝ) :
    level Q (2*(g₀+g*N)*u) (g₀+g*N) (F₁+g*u^2) (2*g*u) g Z X =
      exteriorLevel F₀ F₁ g₀ g (u+Z) (N-X) := by
  rw [h]
  unfold level exteriorLevel
  ring

/-! ## The rate on the uniform ceiling -/

def coreFlow (A : ℝ) : ℝ := (A+1)*(A-3)/2

def u₀ (A a B : ℝ) : ℝ :=
  ((2*A+B)^2-4*(A-a)^2+2)/12 + (4+8*A^2+4*A*B-B^2)/(24*a^2)
def u₁ (A a B : ℝ) : ℝ := (2*A+B)/6 + (2*A-B)/(12*a^2)
def u₂ (a : ℝ) : ℝ := 1/12 - 1/(24*a^2)
def J₁ (A a B N : ℝ) : ℝ := A*(2*A+B)/3 + N*u₁ A a B
def J₂ (A a N : ℝ) : ℝ := A/6 + N*u₂ a

theorem source_difference {A a B Z N X : ℝ} (ha : 0 < a) :
    source A a (B+Z) (N-X) - source A a B N =
      J₁ A a B N*Z + J₂ A a N*Z^2 - X*(u₀ A a B+u₁ A a B*Z+u₂ a*Z^2) := by
  unfold source J₁ J₂ u₀ u₁ u₂
  field_simp
  ring

def Dstar (A a B Q N L m L' Z : ℝ) : ℝ :=
  (A-4)*L - 2*Q + J₁ A a B N - coreFlow A*L' +
    ((2*A-2+2*B)*m - L + J₂ A a N)*Z

def Gstar (A a B Q L m k p g k' Z : ℝ) : ℝ :=
  (A-2+2*B)*k + Q/a^2 - u₀ A a B + coreFlow A*k' +
    (-4*p+2*k+L/a^2-u₁ A a B)*Z +
    (-(A+6+2*B)*g+p+m/a^2-u₂ a)*Z^2

set_option maxHeartbeats 1000000 in
/-- Transport of the two deficits using just the reference equations. -/
theorem ceiling_transport {A a B Q N B' Q' : ℝ}
    (ha : a = (A+1)/2) (ha₀ : 0 < a) (hN : N = (A+1)^2)
    (hB : coreFlow A * B' = 2-(A+2)*B-B^2)
    (hQ : coreFlow A * Q' = -(6+2*B)*Q + source A a B N)
    (Z X P Pb PT L' k' : ℝ) :
    rate A a (B+Z) (N-X) P (levelA A B' Q' L' k' Z X Pb PT) Pb PT =
      (source A a (B+Z) (N-X) - source A a B N) +
      (-(6+2*B)-2*Z+X/a^2)*P + (6+2*B)*Q - coreFlow A*(L'*Z-k'*X) +
      (A+2+2*B+Z)*Z*Pb + ((A-8)*X+X^2/a^2)*PT := by
  have hf : A^2-1-2*a^2 = coreFlow A := by rw [ha]; unfold coreFlow; ring
  have hn : N = 4*a^2 := by rw [ha, hN]; ring
  have hb : 2+(A-4*a)*(B+Z)-(B+Z)^2 = coreFlow A*B'-(A+2+2*B+Z)*Z := by
    rw [hB, ha]
    ring
  have hl : 2*A-4*a-2*(B+Z)-(N-X)/a^2 = -(6+2*B)-2*Z+X/a^2 := by
    rw [hn]
    field_simp
    rw [ha]
    ring
  have ht : 4*a^2+A*(N-X)-(N-X)^2/a^2 =
      2*(A+1)*coreFlow A-((A-8)*X+X^2/a^2) := by
    rw [hn]
    field_simp
    rw [ha]
    unfold coreFlow
    ring
  unfold rate levelA
  rw [hf, hb, hl, ht]
  linear_combination -hQ

set_option maxHeartbeats 1000000 in
/-- The projected flow leaves only Z times a linear polynomial and X times
a quadratic polynomial. In particular no X² or Z³ remains. -/
theorem ceiling_identity {A a B Q N B' Q' : ℝ}
    (ha : a = (A+1)/2) (ha₀ : 0 < a) (hN : N = (A+1)^2)
    (hB : coreFlow A * B' = 2-(A+2)*B-B^2)
    (hQ : coreFlow A * Q' = -(6+2*B)*Q + source A a B N)
    (Z X L m k p g L' k' : ℝ) :
    rate A a (B+Z) (N-X) (level Q L m k p g Z X)
      (levelA A B' Q' L' k' Z X (levelB L m p g Z X) (levelT k p g Z))
      (levelB L m p g Z X) (levelT k p g Z) =
      Z*Dstar A a B Q N L m L' Z + X*Gstar A a B Q L m k p g k' Z := by
  rw [ceiling_transport ha ha₀ hN hB hQ, source_difference ha₀]
  unfold level levelB levelT Dstar Gstar
  ring

/-! ## Departures from the uniform ceiling -/

def Jminus (A b T P PT : ℝ) : ℝ := (4+8*A^2+4*A*b-b^2)/24-P+T*PT
def R₂ (A T PA PT : ℝ) : ℝ := -(2*A+T)/3+2*PA-4*PT
def R₁ (A b T P Pb : ℝ) : ℝ := -4*P+4*b*Pb+(4*A^2+4+2*A*T)/3

set_option maxHeartbeats 1000000 in
/-- The terms independent of t disappear in the difference of the rates. -/
theorem rate_difference {A a t b T P PA Pb PT : ℝ} (ha : 0 < a) (ht : 0 < t) :
    rate A t b T P PA Pb PT - rate A a b T P PA Pb PT =
      (a-t)* (-(a+t)*R₂ A T PA PT - R₁ A b T P Pb +
        (a+t)*T/(a^2*t^2)*Jminus A b T P PT) := by
  unfold rate source R₂ R₁ Jminus
  field_simp
  ring

/-- The last three interval tests give the linear margin used for rigidity. -/
theorem departure_lower {A a t b T P PA Pb PT m : ℝ}
    (ht : 0 < t) (hlo : A-1 ≤ t) (hhi : t ≤ a) (hT : 0 < T)
    (hJ : 0 < Jminus A b T P PT) (h₂ : 0 < -R₂ A T PA PT)
    (h₁ : m ≤ -(a+A-1)*R₂ A T PA PT - R₁ A b T P Pb) :
    (a-t)*m ≤ rate A t b T P PA Pb PT - rate A a b T P PA Pb PT := by
  have ha := ht.trans_le hhi
  rw [rate_difference ha ht]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hhi)
  have hp := mul_nonneg (sub_nonneg.mpr hlo) h₂.le
  have hj : 0 ≤ (a+t)*T/(a^2*t^2)*Jminus A b T P PT := by positivity
  linarith only [hp, h₁, hj]

/-- The five stated interval inequalities, together with the ceiling
identity and the fluid constraints, imply a strict quantitative bound. -/
theorem sharp_inner {A a t b T N Z P PA Pb PT D G : ℝ}
    (ht : 0 < t) (hlo : A-1 ≤ t) (hhi : t ≤ a)
    (hN : 0 < N) (hT : 0 < T) (hZ : 0 < Z)
    (hc : N / 8 * Z < N / T - 1)
    (hr : rate A a b T P PA Pb PT = Z*D + (N-T)*G)
    (hG : 13/100 < G)
    (hDG : 390/100 < (8 + N*Z)*D + N^2*G)
    (hJ : 90/100 < Jminus A b T P PT)
    (h₂ : 190/100 < -R₂ A T PA PT)
    (h₁ : 17/100 < -(a+A-1)*R₂ A T PA PT - R₁ A b T P Pb) :
    (a-t)*(17/100) < rate A t b T P PA Pb PT ∧
      0 < rate A t b T P PA Pb PT := by
  have hs := ceiling_positive hN hZ (joint_constraint hN hT hZ hc).1
    (lt_trans (by positivity) hG) (lt_trans (by positivity) hDG)
  have hd := departure_lower ht hlo hhi hT (lt_trans (by positivity) hJ)
    (lt_trans (by positivity) h₂) h₁.le
  have hm : 0 ≤ (a-t)*(17/100) :=
    mul_nonneg (sub_nonneg.mpr hhi) (by positivity)
  have h : (a-t)*(17/100) < rate A t b T P PA Pb PT := by
    linarith only [hs, hd, hr]
  exact ⟨h, hm.trans_lt h⟩

/-- The inner comparison with the actual coefficients, slopes and reference
equations. The hypotheses on G, D and the three departure terms are exactly
the five certified inequalities on the physical box. -/
theorem uniform_core_rate {A a B Q N B' Q' t T Z L m k p g : ℝ}
    (ha : a = (A+1)/2) (hN : N = (A+1)^2)
    (hB : coreFlow A * B' = 2-(A+2)*B-B^2)
    (hQ : coreFlow A * Q' = -(6+2*B)*Q + source A a B N)
    (ht : 0 < t) (hlo : A-1 ≤ t) (hhi : t ≤ a)
    (hT : 0 < T) (hZ : 0 < Z) (hc : N / 8 * Z < N / T - 1) :
    let b := B+Z
    let X := N-T
    let P := level Q L m k p g Z X
    let Pb := levelB L m p g Z X
    let PT := levelT k p g Z
    let PA := levelA A B' Q' (15/8) (3/20) Z X Pb PT
    let D := Dstar A a B Q N L m (15/8) Z
    let G := Gstar A a B Q L m k p g (3/20) Z
    13/100 < G →
    390/100 < (8 + N*Z)*D + N^2*G →
    90/100 < Jminus A b T P PT →
    190/100 < -R₂ A T PA PT →
    17/100 < -(a+A-1)*R₂ A T PA PT - R₁ A b T P Pb →
    (a-t)*(17/100) < rate A t b T P PA Pb PT ∧
      0 < rate A t b T P PA Pb PT := by
  intro b X P Pb PT PA D G hG hDG hJ h₂ h₁
  have ha₀ := ht.trans_le hhi
  have hN₀ : 0 < N := by
    have hs : 0 < A+1 := by linarith only [ha, ha₀]
    rw [hN]
    positivity
  have hr := ceiling_identity ha ha₀ hN hB hQ Z (N-T) L m k p g (15/8) (3/20)
  rw [sub_sub_cancel] at hr
  exact sharp_inner ht hlo hhi hN₀ hT hZ hc hr hG hDG hJ h₂ h₁

end KerrGaps.Spin
