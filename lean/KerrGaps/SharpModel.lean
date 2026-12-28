import KerrGaps.SharpWitness
import KerrGaps.SharpFlow
import KerrGaps.PressureExact

/-!
# Relating the integer polynomials to the uniform ODE

The constants are exact. The two central equalities remove the constant
terms in the residuals before division by x.
-/

noncomputable section
namespace KerrGaps.Sharp.Tube

open Set Enclosure
open Pressure.Certificate (value diff derivative)

def coord (A : ℝ) : ℝ := (3-A)/4

theorem coord_range {A : ℝ} (h : A ∈ Ico (5/3 : ℝ) 3) :
    0 < coord A ∧ coord A ≤ 1/3 := by
  unfold coord
  constructor <;> linarith only [h.1,h.2]

def central (c : Reference) : ℝ := (224+72*c.B₀+5*c.B₀^2)/(3*(6+2*c.B₀))

theorem central_eq (c : Reference) :
    3*(6+2*c.B₀)*central c = 224+72*c.B₀+5*c.B₀^2 := by
  have hp := c.pos
  exact mul_div_cancel₀ _ (show (3:ℝ)*(6+2*c.B₀) ≠ 0 by positivity)

theorem b_zero (c : Reference) :
    c.B₀ ∈ Icc (3722813232690143299253057339/10^28) (3722813232690143299253057343/10^28) := by
  have hp := c.pos
  constructor
  · by_contra! h
    have hh := mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (by positivity : 0 < c.B₀+3722813232690143299253057339/10^28)
    linarith only [c.root, hh, h]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by positivity : 0 < c.B₀+3722813232690143299253057343/10^28)
    linarith only [c.root, hh, h]

theorem q_zero (c : Reference) :
    central c ∈ Icc (1242962839716704859756361317/10^26) (1242962839716704859756361321/10^26) := by
  obtain ⟨hl,hu⟩ := b_zero c
  have hp := c.pos
  have hd : 0 < 3*(6+2*c.B₀) := by positivity
  unfold central
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [c.root, hl, hu]
  · apply (div_le_iff₀ hd).mpr
    linarith only [c.root, hl, hu]

def P (l : List ℤ) (t : ℝ) : ℝ := value l t / (scale : ℝ)
def slope (l : List ℤ) := P (diff (0::l))
def approx (r : ℝ) (l : List ℤ) (A : ℝ) : ℝ := r + coord A * P l (coord A)
def deriv (l : List ℤ) (A : ℝ) : ℝ := -slope l (coord A)/4

theorem derivative_approx (r : ℝ) (l : List ℤ) (A : ℝ) :
    HasDerivAt (approx r l) (deriv l A) A := by
  have hd : HasDerivAt coord (-1/4) A := ((hasDerivAt_id' A).const_sub 3).div_const 4
  have hf := (((derivative (0::l) (coord A)).div_const (scale : ℝ)).comp A hd).const_add r
  convert hf using 1
  · ext a
    simp only [approx, Function.comp_apply, Pressure.Certificate.cons, Int.cast_zero, zero_add, P]
    ring
  · unfold deriv slope P
    ring

theorem enclosed (l : List ℤ) (t : ℝ) : Covers t (poly l) (P l t) := by
  induction l with
  | nil =>
    change (0 : ℝ) / scale = 0
    exact zero_div _
  | cons a r ih =>
    have h : (Band.mk a a).Has ((a:ℝ)/scale) := by
      simp only [Band.Has, mul_div_cancel₀ _ scale_real.ne', le_refl, and_self]
    refine ⟨_,_,h,ih,?_⟩
    rw [P, Pressure.Certificate.cons, P]
    ring

def env (c : Reference) (A z : ℝ) : Var → ℝ
  | .x => coord A
  | .b₀ => c.B₀
  | .q₀ => central c
  | .b => P bList (coord A)
  | .q => P qList (coord A)
  | .bx => slope bList (coord A)
  | .qx => slope qList (coord A)
  | .offset => z

theorem models (c : Reference) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1/10^22) :
    ∀ a, Covers (coord A) (coeff a) (env c A z a) := by
  intro a
  cases a with
  | x => exact ⟨0,1,Band.zero,Covers.single Band.one,by rw [env]; ring⟩
  | b₀ =>
    obtain ⟨hl,hu⟩ := b_zero c
    apply Covers.single
    norm_num [env, Band.Has, scale]
    constructor <;> linarith only [hl,hu]
  | q₀ =>
    obtain ⟨hl,hu⟩ := q_zero c
    apply Covers.single
    norm_num [env, Band.Has, scale]
    constructor <;> linarith only [hl,hu]
  | b | q | bx | qx => exact enclosed _ _
  | offset =>
    apply Covers.single
    norm_num [env, Band.Has, scale]
    constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem bound {A z : ℝ} (c : Reference) (hz : |z| ≤ 1/10^22)
    {i : Band} (hi : i.Has (coord A)) {e : E} {l u : ℤ} (he : within (result e i) l u) :
    (l : ℝ)/scale ≤ e.val (env c A z) ∧ e.val (env c A z) ≤ u/(scale : ℝ) :=
  ((Expr.sound (models c A hz) e).range hi).between _ _ he.1 he.2

theorem zero_offset : |(0 : ℝ)| ≤ 1/10^22 := by norm_num

end KerrGaps.Sharp.Tube
