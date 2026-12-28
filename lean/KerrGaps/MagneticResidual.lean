import KerrGaps.MagneticWitness

/-!
# Transporting the magnetic polynomial errors

The same singular-endpoint estimate as for rotation applies. Its
damping coefficient is bounded using the central root as a lower
bound on the exact solution and one interval test on the polynomial.
-/

noncomputable section
namespace KerrGaps.Uniform.AxialCheck

open Set Enclosure Sharp Sharp.Tube

structure Valid (c : Channel) (p : Candidate) : Prop where
  root : p.α.Has c.m.α
  index : (p.μ:ℝ) = c.m.μ
  norm : within (output p residual) (-200000000) 200000000
  rate : within (output p test) (3*scale) (8*scale)

theorem static_ok : Valid static plus := by
  refine ⟨?_,?_,residual_plus,test_plus⟩
  · exact Band.one
  norm_num [plus,static,Power.Mode.static]

theorem irrotational_ok : Valid irrotational minus := by
  refine ⟨?_,?_,residual_minus,test_minus⟩
  · change Band.Has ⟨1561552812808830274910704927986,1561552812808830274910704927988⟩
      ((Real.sqrt 17-1)/2)
    norm_num [Band.Has,scale]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
    constructor <;> nlinarith only [h,Real.sqrt_nonneg 17]
  norm_num [minus,irrotational,Power.Mode.irrotational]

def assign (c : Channel) (p : Candidate) (A : ℝ) : Var → ℝ
  | .x => coord A
  | .b₀ => c.m.α
  | .q₀ => c.m.μ
  | .b => P p.l (coord A)
  | .bx => Tube.slope p.l (coord A)
  | _ => 0

def err (c : Channel) (p : Candidate) (a : ℝ) := c.core a-approx c.m.α p.l a
def rate (c : Channel) (p : Candidate) (a : ℝ) :=
  contactRate c.σ c.n a (c.core a) ((a+1)/2) - Tube.deriv p.l a
def damp (c : Channel) (p : Candidate) (a : ℝ) :=
  c.m.μ-4*coord a+c.core a+approx c.m.α p.l a

variable {c : Channel} {p : Candidate} {a : ℝ}

theorem finite (c : Channel) (p : Candidate) :
    ∃ M : ℝ, ∀ a ∈ Tube.domain, |err c p a| ≤ M := by
  have hc : ContinuousOn (fun a => |err c p a|) (Icc (5/3 : ℝ) 3) := by
    apply ContinuousOn.abs
    intro a ha
    exact ((c.core_cont ⟨by linarith only [ha.1],ha.2⟩).sub
      (derivative_approx c.m.α p.l a).continuousAt).continuousWithinAt
  obtain ⟨a,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  exact ⟨|err c p a|,fun _ h => hm (Ico_subset_Icc_self h)⟩

theorem identity (c : Channel) (p : Candidate) (ha : a ∈ Tube.domain) :
    Spin.coreFlow a * rate c p a + damp c p a * err c p a =
      -coord a * residual.val (assign c p a) := by
  simp only [residual, test, B, Expr.plus, Expr.times, Expr.minus]
  norm_num [OfNat.ofNat, Expr.val, b₀, q₀, x, bx, Tube.b, assign]
  have hd := Ceiling.uniform_delta (Tube.interior ha).1 ha.2
  have he : Spin.coreFlow a*contactRate c.σ c.n a (c.core a) ((a+1)/2) =
      Axial.rate c.σ c.n a (c.core a) ((a+1)/2) := by
    rw [contactRate,show Spin.coreFlow a = -Axial.delta a ((a+1)/2) by
        rw [hd.1,Spin.coreFlow]; ring,neg_mul,mul_div_cancel₀ _ hd.2.ne', neg_neg]
  rw [Axial.rate] at he
  rw [rate,mul_sub,he,damp,err,approx,Tube.deriv,Spin.coreFlow,← c.root,c.μ,coord]
  ring

namespace Valid
variable (v : Valid c p)
include v

theorem covers (a : ℝ) : ∀ i, Covers (coord a) (table p i) (assign c p a i) := by
  intro i
  cases i with
  | x => exact ⟨0,1,Band.zero,Covers.single Band.one,by rw [assign]; ring⟩
  | b₀ => exact Covers.single v.root
  | q₀ =>
    rw [assign, ← v.index]
    exact Covers.single (Band.integer _)
  | b | bx => exact enclosed _ _
  | q | qx | offset => exact Covers.single Band.zero

theorem bound {i : Band} (hi : i.Has (coord a)) {e : E} {l u : ℤ}
    (he : within (output p e i) l u) :
    (l : ℝ)/scale ≤ e.val (assign c p a) ∧ e.val (assign c p a) ≤ u/(scale : ℝ) :=
  ((Expr.sound (v.covers a) e).range hi).between _ _ he.1 he.2

theorem damping (ha : a ∈ Tube.domain) : 3 ≤ damp c p a := by
  have hd := (v.bound (point ha) v.rate).1
  simp only [test, B, Expr.plus, Expr.times, Expr.minus] at hd
  norm_num [OfNat.ofNat, Expr.val, b₀, q₀, x, Tube.b, assign,scale] at hd
  have hb : c.m.α ≤ c.core a := c.lower (coord_range ha).1.le
    ((coord_range ha).2.trans_lt (by norm_num))
  rw [damp,approx]
  linarith only [hd,hb]

theorem error (ha : a ∈ Tube.domain) : |err c p a| ≤ (1/10^22)*coord a := by
  refine singular_error (err c p) (AxialCheck.rate c p) (1/10^22) (by norm_num) (finite c p) ?_ ?_ ha
  · intro y hy
    exact ((c.core_deriv (Tube.interior hy)).sub
      (derivative_approx c.m.α p.l y)).hasDerivWithinAt
  intro y hy
  refine ⟨_,v.damping hy,?_⟩
  have hb := v.bound (point hy) v.norm
  norm_num [scale] at hb
  rw [identity c p hy, abs_mul, abs_neg, abs_of_pos (coord_range hy).1,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith only [hb.1,hb.2]))
    (coord_range hy).1.le

theorem join {l u : ℤ} (he : within (output p B atJoin) l u) :
    c.core (5/3) ∈ Icc ((l:ℝ)/scale-1/10^22) ((u:ℝ)/scale+1/10^22) := by
  have hp := v.bound join_coord he
  change _ ≤ approx c.m.α p.l (5/3) ∧ approx c.m.α p.l (5/3) ≤ _ at hp
  have hb := abs_le.mp (v.error (by constructor <;> norm_num : (5/3:ℝ) ∈ Tube.domain))
  rw [err,coord] at hb
  constructor <;> linarith only [hp.1,hp.2,hb.1,hb.2]

end Valid
end KerrGaps.Uniform.AxialCheck
