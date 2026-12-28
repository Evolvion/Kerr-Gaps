import KerrGaps.UniformSeries
import Mathlib.Analysis.Real.Sqrt

/-!
# Constructing the uniform axial series

The dipole and both magnetic quadrupoles share a recurrence.
Only previously constructed coefficients enter each step. A geometric
majorant is sufficient because the auxiliary continuation ends at x=1/2.
-/

noncomputable section
namespace KerrGaps.Sharp.Power
open Finset

def root : ℝ := (Real.sqrt 33 - 5)/2

theorem root_sq : root^2+5*root = 2 := by
  unfold root
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]

theorem root_pos : 0 < root := by
  unfold root
  linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 5)).mpr (by norm_num : (5:ℝ)^2 < 33)]

theorem root_upper : root ≤ 3/8 := by
  unfold root
  linarith only [(Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 23/4)).mpr
    (by norm_num : (33:ℝ) ≤ (23/4)^2)]

def inner (p q : Seq) (n : ℕ) := ∑ j ∈ range n, p (j+1)*q (n-j)

theorem product_succ (p q : Seq) (n : ℕ) :
    times p q (n+1) = inner p q n + p (n+1)*q 0 + p 0*q (n+1) := by
  unfold times inner
  rw [sum_range_succ', sum_range_succ]
  simp

/-- Only indices at most n contribute. -/
theorem inner_eq {p p' q q' : Seq} {n : ℕ}
    (a : ∀ i ≤ n, p i = p' i) (b : ∀ i ≤ n, q i = q' i) :
    inner p q n = inner p' q' n := by
  apply sum_congr rfl
  intro i hi
  rw [a _ (mem_range.mp hi), b _ (Nat.sub_le _ _)]

theorem positive_inner_bound {p q : Seq} {n : ℕ} {u v : ℝ}
    (hp : ∀ i ≤ n, 0 < i → |p i| ≤ u*2^i) (hq : ∀ i ≤ n, 0 < i → |q i| ≤ v*2^i) :
    |inner p q n| ≤ n*(u*v*2^(n+1)) := by
  unfold inner
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_card_nsmul (range n) (fun i => |p (i+1)*q (n-i)|) (u*v*2^(n+1)) (by
    intro i hi
    have hl := mem_range.mp hi
    have he : i+1+(n-i) = n+1 := by omega
    rw [abs_mul]
    refine (mul_le_mul (hp _ hl (Nat.succ_pos _)) (hq _ (Nat.sub_le _ _) (by omega)) (abs_nonneg _)
      ((abs_nonneg _).trans (hp _ hl (Nat.succ_pos _)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add, he])
  simpa only [card_range, nsmul_eq_mul] using h

theorem inner_bound {p q : Seq} {n : ℕ} {u v : ℝ}
    (hp : ∀ i ≤ n, |p i| ≤ u*2^i) (hq : ∀ i ≤ n, |q i| ≤ v*2^i) :
    |inner p q n| ≤ n*(u*v*2^(n+1)) :=
  positive_inner_bound (fun i hi _ => hp i hi) (fun i hi _ => hq i hi)

def past {n : ℕ} (f : ∀ i, i < n → ℝ) : Seq :=
  fun i => if h : i < n then f i h else 0

/-- The selected stationary root and the coefficient of the linear
term at the center. The forcing term is fixed by the root equation. -/
structure Mode where
  α : ℝ
  μ : ℝ
  pos : 0 < α
  slope : 1 ≤ μ

namespace Mode

variable (m : Mode)

def step : (n : ℕ) → (∀ i, i < n → ℝ) → ℝ
  | 0, _ => m.α
  | n+1, f => ((2*n+4)*f n (Nat.lt_succ_self n) - inner (past f) (past f) n) /
      (2*n+2+m.μ+2*m.α)

def coeff (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℝ) n m.step

theorem zero : m.coeff 0 = m.α := by
  rw [coeff, Nat.strongRecOn_eq]
  rfl

theorem succ (n : ℕ) : m.coeff (n+1) =
    ((2*n+4)*m.coeff n - inner m.coeff m.coeff n)/(2*n+2+m.μ+2*m.α) := by
  let f : ∀ i, i < n+1 → ℝ := fun i _ => m.coeff i
  have he : ∀ i ≤ n, past f i = m.coeff i := by
    intro i hi
    exact dite_eq_left (Nat.lt_succ_of_le hi)
  rw [coeff, Nat.strongRecOn_eq]
  change ((2*(n:ℝ)+4)*m.coeff n - inner (past f) (past f) n)/(2*n+2+m.μ+2*m.α) = _
  rw [inner_eq he he]

theorem identity {k : ℝ} (hk : m.α^2 + m.μ*m.α = k) (n : ℕ) :
    drag m.coeff n =
      const k n - m.μ*m.coeff n + 4*shift m.coeff n - times m.coeff m.coeff n := by
  cases n with
  | zero =>
    simp [drag,degree,shift,const,times,m.zero]
    linarith only [hk]
  | succ n =>
    have hp := m.pos
    have hu := zero_lt_one.trans_le m.slope
    have hh := (eq_div_iff (by positivity : 2*(n:ℝ)+2+m.μ+2*m.α ≠ 0)).mp (m.succ n)
    rw [product_succ, m.zero]
    simp only [drag,degree,shift,const,Nat.cast_succ,Nat.succ_ne_zero,ite_false]
    linarith only [hh]

theorem equation {k x M : ℝ} (hk : m.α^2 + m.μ*m.α = k)
    (bound : Major m.coeff M) (hx : |x| < 1/2) :
    2*x*(1-x)*Power.slope m.coeff x =
      k-(m.μ-4*x)*series m.coeff x - (series m.coeff x)^2 := by
  have h := bound.sum hx
  have hr := ((constant x k).sub (h.scale m.μ) |>.add (h.shifted.scale 4)).sub (h.product h)
  have he : Sum (drag m.coeff) x
      (k-m.μ*series m.coeff x + 4*(x*series m.coeff x) - series m.coeff x*series m.coeff x) := by
    exact (show HasSum _ _ from hr).congr_fun (fun n => by rw [m.identity hk])
  exact ((show HasSum _ _ from bound.rate hx).unique he).trans (by ring)

end Mode

def dipole : Mode := ⟨root,5,root_pos,by norm_num⟩
def bSeq := dipole.coeff

theorem b_zero : bSeq 0 = root := dipole.zero

theorem b_step (n : ℕ) :
    bSeq (n+1) = ((2*n+4)*bSeq n - inner bSeq bSeq n)/(2*n+7+2*root) := by
  change dipole.coeff (n+1) = _
  rw [dipole.succ,show 2*(n:ℝ)+2+dipole.μ+2*dipole.α = 2*n+7+2*root by
    change 2*(n:ℝ)+2+5+2*root = _
    ring]
  rfl

theorem b_major : Major bSeq (3/8) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [b_zero, abs_of_pos root_pos, pow_zero, mul_one]; exact root_upper
    | succ n =>
      have hp := root_pos
      have hd : (0:ℝ) < 2*n+7+2*root := by positivity
      have h := inner_bound (n := n) (p := bSeq) (q := bSeq)
        (u := 3/8) (v := 3/8) (fun i hi => ih i (Nat.lt_succ_of_le hi))
        (fun i hi => ih i (Nat.lt_succ_of_le hi))
      rw [b_step, abs_div, abs_of_pos hd, div_le_iff₀ hd]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+4)]
      have hm := mul_le_mul_of_nonneg_left (ih _ (Nat.lt_succ_self n))
        (by positivity : 0 ≤ 2*(n:ℝ)+4)
      rw [pow_succ] at h ⊢
      linarith only [hm, h, show 0 < (2:ℝ)^n by positivity,
        show 0 ≤ (n:ℝ)*2^n by positivity, show 0 < root*2^n by positivity]

theorem b_equation {x : ℝ} (hx : |x| < 1/2) :
    2*x*(1-x)*slope bSeq x = 2-(5-4*x)*series bSeq x - (series bSeq x)^2 :=
  dipole.equation (k := 2) (M := 3/8) root_sq b_major hx

end KerrGaps.Sharp.Power
