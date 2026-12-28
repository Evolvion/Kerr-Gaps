import KerrGaps.UniformDipole

/-!
# Common convergent series for axial quadrupoles

The term of degree zero may exceed one, but it does not enter the
interior convolution. Keeping it separate gives a geometric estimate
for every higher coefficient, valid for both fluid prescriptions.
-/

noncomputable section
namespace KerrGaps.Sharp.Power.Mode

theorem high (m : Mode) (n : ℕ) (hn : 0 < n) :
    |m.coeff n| ≤ 1*2^n := by
  have ha := m.pos
  have hμ := zero_lt_one.trans_le m.slope
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hd : (0:ℝ) < 2*(n:ℝ)+2+m.μ+2*m.α := by positivity
      have hh := positive_inner_bound (n := n) (p := m.coeff) (q := m.coeff) (u := 1) (v := 1)
        (fun i hi => ih i (Nat.lt_succ_of_le hi)) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      rw [m.succ,abs_div,abs_of_pos hd,div_le_iff₀ hd]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+4)]
      by_cases he : n = 0
      · subst n
        rw [m.zero, abs_of_pos ha]
        norm_num at hh ⊢
        rw [hh,abs_zero]
        linarith
      have hm := mul_le_mul_of_nonneg_left (ih n (Nat.lt_succ_self n) (Nat.pos_of_ne_zero he))
        (by positivity : 0 ≤ 2*(n:ℝ)+4)
      rw [pow_succ] at hh ⊢
      linarith only [hm,hh,show 0 < m.μ * 2^n by positivity, show 0 < m.α * 2^n by positivity]

theorem major (m : Mode) (hu : m.α ≤ 2) : Major m.coeff 2 := by
  intro n
  by_cases hn : n = 0
  · rw [hn,m.zero,abs_of_pos m.pos,pow_zero,mul_one]; exact hu
  exact (m.high n (Nat.pos_of_ne_zero hn)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

def static : Mode := ⟨1,5,by norm_num,by norm_num⟩
def irrotational : Mode :=
  ⟨(Real.sqrt 17-1)/2,1,by
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by norm_num : (1:ℝ)^2 < 17)],
    le_rfl⟩

theorem static_eq : static.α^2 + static.μ*static.α = 6 := by norm_num [static]
theorem irrotational_eq : irrotational.α^2 + irrotational.μ*irrotational.α = 4 := by
  dsimp only [irrotational]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]

theorem static_major : Major static.coeff 2 := static.major (by norm_num [static])
theorem irrotational_major : Major irrotational.coeff 2 :=
  irrotational.major (by
    dsimp only [irrotational]
    linarith only [(Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 5)).mpr
      (by norm_num : (17:ℝ) ≤ 5^2)])

end KerrGaps.Sharp.Power.Mode
