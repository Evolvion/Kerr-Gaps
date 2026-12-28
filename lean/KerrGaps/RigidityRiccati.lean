import KerrGaps.RigidityDamping

/-!
# The axial and electric crossing equations

For a Riccati equation with a positive source the relative error b/B−1
is damped. Its residual is the difference of the two vector fields at
the *same actual b*. This gives a direct alternative to compactness of
the family of response trajectories in the infinite past.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- F(a,t,b) = source + linear*b − square*b². -/
structure Law where
  source : ℝ → ℝ → ℝ
  linear : ℝ → ℝ → ℝ
  square : ℝ → ℝ → ℝ

namespace Law

def eval (P : Law) (a t b : ℝ) : ℝ :=
  P.source a t + P.linear a t * b - P.square a t * b^2

/-- σ=1,n=2 is the rotational dipole. Either sign is permitted here. -/
def axial (σ n : ℝ) : Law where
  source a _ := n/a
  linear a t := ((2*σ-1)*a - 4*σ*t)/a
  square a _ := 1/a

def electric : Law where
  source a t := 4*t^2/a
  linear _ _ := 1
  square a t := 1/(a*t^2)

theorem axial_eq (σ n a t b : ℝ) :
    (axial σ n).eval a t b =
      (n + ((2*σ-1)*a - 4*σ*t)*b - b^2)/a := by
  unfold eval axial
  simp only [div_eq_mul_inv]
  ring

theorem electric_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b : ℝ) :
    electric.eval a t b = (4*t^2 + a*b - b^2/t^2)/a := by
  unfold eval electric
  field_simp

/-- Uniform continuity is only needed on a box with t bounded away
from zero, even though t vanishes at every regular stellar center. -/
structure Regular (P : Law) (d M c : ℝ) : Prop where
  cont : ContinuousOn (fun z : ℝ × ℝ × ℝ => P.eval z.1 z.2.1 z.2.2)
    (Icc (1,d,0) (3,3,M))
  source : ∀ a t : ℝ, a ∈ Icc (1 : ℝ) 3 → d ≤ t → c ≤ P.source a t
  square : ∀ a t : ℝ, a ∈ Icc (1 : ℝ) 3 → d ≤ t → 0 ≤ P.square a t

variable {d M c : ℝ}

theorem axial_regular {n : ℝ} (hn : 0 < n) (σ : ℝ) :
    (axial σ n).Regular d M (n/3) := by
  constructor
  · have hc : Continuous (fun z : ℝ × ℝ × ℝ =>
        n + ((2*σ-1)*z.1 - 4*σ*z.2.1)*z.2.2 - z.2.2^2) :=
      (continuous_const.add
        (((continuous_const.mul continuous_fst).sub
          (continuous_const.mul (continuous_fst.comp continuous_snd))).mul
          (continuous_snd.comp continuous_snd))).sub
            ((continuous_snd.comp continuous_snd).pow 2)
    simp only [axial_eq]
    exact hc.continuousOn.div continuous_fst.continuousOn
      (fun z hz => (lt_of_lt_of_le zero_lt_one hz.1.1).ne')
  · intro a t ha _
    exact div_le_div_of_nonneg_left hn.le (zero_lt_one.trans_le ha.1) ha.2
  · intro a t ha _
    exact div_nonneg zero_le_one (zero_le_one.trans ha.1)

theorem electric_regular (hd : 0 < d) : electric.Regular d M (4*d^2/3) := by
  constructor
  · have ca : Continuous (fun z : ℝ × ℝ × ℝ => z.1) := continuous_fst
    have ct : Continuous (fun z : ℝ × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
    have cb : Continuous (fun z : ℝ × ℝ × ℝ => z.2.2) := continuous_snd.comp continuous_snd
    have hp (z : ℝ × ℝ × ℝ) (hz : z ∈ Icc (1,d,0) (3,3,M)) : 0 < z.1 :=
      zero_lt_one.trans_le (show 1 ≤ z.1 ∧ d ≤ z.2.1 ∧ 0 ≤ z.2.2 from hz.1).1
    have hq (z : ℝ × ℝ × ℝ) (hz : z ∈ Icc (1,d,0) (3,3,M)) : 0 < z.2.1 :=
      hd.trans_le (show 1 ≤ z.1 ∧ d ≤ z.2.1 ∧ 0 ≤ z.2.2 from hz.1).2.1
    unfold eval electric
    exact ((((continuous_const.mul (ct.pow 2)).continuousOn.div ca.continuousOn
      (fun z hz => (hp z hz).ne')).add
      (continuous_const.mul cb).continuousOn).sub
        ((continuousOn_const.div (ca.mul (ct.pow 2)).continuousOn (fun z hz =>
          (mul_pos (hp z hz) (sq_pos_of_pos (hq z hz))).ne')).mul (cb.pow 2).continuousOn))
  · intro a t ha ht
    have hp := zero_lt_one.trans_le ha.1
    exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*d^2) hp ha.2).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le ht 2) (by norm_num)) hp.le)
  · intro a t ha _
    exact div_nonneg zero_le_one (mul_nonneg (zero_le_one.trans ha.1) (sq_nonneg _))

/-- A bounded nonnegative solution on the normalized past. -/
structure Solution (P : Law) (A t b : ℝ → ℝ) (M : ℝ) : Prop where
  cont : ContinuousOn b (Iic 0)
  range : ∀ x ≤ 0, b x ∈ Icc 0 M
  deriv : ∀ x < 0, HasDerivWithinAt b (P.eval (A x) (t x) (b x)) (Ici x) x

def relative (b B : ℝ → ℝ) (x : ℝ) : ℝ := b x / B x - 1

def damping (P : Law) (R S b B : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.source (R x) (S x) / B x + P.square (R x) (S x) * b x

def remainder (P : Law) (A t R S b B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (P.eval (A x) (t x) (b x) - P.eval (R x) (S x) (b x)) / B x

/-- Compensating the linear part with the reference equation produces
damping of a fixed sign independent of the original linear coefficient. -/
theorem relative_rate {P : Law} {A t R S b B : ℝ → ℝ}
    (hb : P.Solution A t b M) (hB : P.Solution R S B M)
    {x : ℝ} (hx : x < 0) (hp : 0 < B x) :
    HasDerivWithinAt (relative b B)
      (-P.damping R S b B x * relative b B x + P.remainder A t R S b B x) (Ici x) x := by
  unfold relative
  convert ((hb.deriv x hx).div (hB.deriv x hx) hp.ne').sub_const 1 using 1
  unfold damping remainder eval
  field_simp
  ring

end Law
end KerrGaps.Rigidity
