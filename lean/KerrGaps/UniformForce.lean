import KerrGaps.UniformDipole

/-!
# The polynomial source in the forced reference equation

The convolution of the two dipole series introduces one factor n+1.
Keeping this factor in the estimate avoids any loss in the radius.
-/

noncomputable section
namespace KerrGaps.Sharp.Power
open Finset

def Mild (p : Seq) : Prop := ∀ n : ℕ, |p n| ≤ ((n:ℝ)+1)*2^n

theorem Mild.shifted {p : Seq} (hp : Mild p) : Mild (shift p) := by
  rintro (_|n)
  · norm_num [shift]
  · rw [shift,pow_succ,Nat.cast_succ]
    linarith only [hp n,show 0 ≤ (n:ℝ)*2^n by positivity,show (0:ℝ)<2^n by positivity]

theorem one_mild : Mild (const 1) := by
  rintro (_|n)
  · norm_num [const]
  · simp only [const, Nat.succ_ne_zero, ite_false, abs_zero]
    positivity

theorem b_mild : Mild bSeq := by
  intro n
  exact (b_major n).trans (mul_le_mul_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

theorem square_mild : Mild (times bSeq bSeq) := by
  intro n
  unfold times
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_card_nsmul (range (n+1)) (fun j => |bSeq j*bSeq (n-j)|)
    ((2:ℝ)^n) (by
      intro i hi
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul]
      apply (mul_le_mul (b_major i) (b_major (n-i)) (abs_nonneg _) (by positivity)).trans
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hl]
      linarith only [show (0:ℝ) < 2^n by positivity])
  simpa only [card_range, nsmul_eq_mul, Nat.cast_succ] using hh

def sqB : Seq := times bSeq bSeq

def source : Seq := fun n =>
  (224*const 1 n - 872*shift (const 1) n + 1264*shift (shift (const 1)) n
    - 800*shift (shift (shift (const 1))) n + 192*shift (shift (shift (shift (const 1)))) n
    + 72*bSeq n - 216*shift bSeq n + 208*shift (shift bSeq) n - 64*shift (shift (shift bSeq)) n
    + 5*sqB n - 10*shift sqB n + 4*shift (shift sqB) n) / 3

def force (x u : ℝ) : ℝ :=
  (224+x*(-872+x*(1264+x*(-800+192*x))) +
    (72+x*(-216+x*(208-64*x)))*u + (5+x*(-10+4*x))*u^2) / 3

theorem force_series {x : ℝ} (hx : |x| < 1/2) : Sum source x (force x (series bSeq x)) := by
  have h := constant x 1
  have b := b_major.sum hx
  have q : Sum sqB x (series bSeq x*series bSeq x) := b.product b
  have ha := ((h.scale 224).sub (h.shifted.scale 872)).add (h.shifted.shifted.scale 1264)
  have hc := (ha.sub (h.shifted.shifted.shifted.scale 800)).add
    (h.shifted.shifted.shifted.shifted.scale 192)
  have hd := ((hc.add (b.scale 72)).sub (b.shifted.scale 216)).add
    (b.shifted.shifted.scale 208)
  have he := ((hd.sub (b.shifted.shifted.shifted.scale 64)).add (q.scale 5)).sub
    (q.shifted.scale 10)
  have hf := (he.add (q.shifted.shifted.scale 4)).scale (1/3)
  unfold Sum at hf ⊢
  convert hf using 1
  · funext n
    unfold source
    ring
  · unfold force
    ring

theorem source_bound (n : ℕ) : |source n| ≤ 2048*((n:ℝ)+1)*2^n := by
  have sq : Mild sqB := square_mild
  have h₀ := abs_le.mp (one_mild n)
  have h₁ := abs_le.mp (one_mild.shifted n)
  have h₂ := abs_le.mp (one_mild.shifted.shifted n)
  have h₃ := abs_le.mp (one_mild.shifted.shifted.shifted n)
  have h₄ := abs_le.mp (one_mild.shifted.shifted.shifted.shifted n)
  have b₀ := abs_le.mp (b_mild n)
  have b₁ := abs_le.mp (b_mild.shifted n)
  have b₂ := abs_le.mp (b_mild.shifted.shifted n)
  have b₃ := abs_le.mp (b_mild.shifted.shifted.shifted n)
  have q₀ := abs_le.mp (sq n)
  have q₁ := abs_le.mp (sq.shifted n)
  have q₂ := abs_le.mp (sq.shifted.shifted n)
  rw [abs_le, source]
  constructor <;> linarith

end KerrGaps.Sharp.Power
