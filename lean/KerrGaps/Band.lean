import KerrGaps.Orthant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational interval arithmetic for the uniform reference

An endpoint is an integer in units of 10⁻³⁰. Each product is rounded
outwards by Euclidean division. The scale sets the cost and tightness,
never the soundness, of an inequality.
-/

namespace KerrGaps.Enclosure

def scale : ℤ := 1000000000000000000000000000000

theorem scale_pos : 0 < scale := by decide
theorem scale_real : 0 < (scale : ℝ) := Int.cast_pos.mpr scale_pos

structure Band where
  lo : ℤ
  hi : ℤ
  deriving Repr

namespace Band

def Has (b : Band) (r : ℝ) : Prop :=
  (b.lo : ℝ) ≤ scale*r ∧ (scale : ℝ)*r ≤ b.hi

def point (i : ℤ) : Band := ⟨i*scale, i*scale⟩
def add (a b : Band) : Band := ⟨a.lo+b.lo, a.hi+b.hi⟩
def neg (a : Band) : Band := ⟨-a.hi, -a.lo⟩
def low (a b : Band) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def high (a b : Band) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def mul (a b : Band) : Band := ⟨low a b / scale, -(-high a b / scale)⟩

theorem integer (i : ℤ) : (point i).Has (i : ℝ) := by
  simp [Has, point, mul_comm]

theorem zero : (point 0).Has 0 := by simpa using integer 0
theorem one : (point 1).Has 1 := by simpa using integer 1

variable {a b : Band} {x y : ℝ}

theorem Has.add (ha : a.Has x) (hb : b.Has y) : (a.add b).Has (x+y) := by
  simp only [Has, Band.add, Int.cast_add, mul_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Has.neg (ha : a.Has x) : a.neg.Has (-x) := by
  simp only [Has, Band.neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

private theorem linear {l u r s : ℝ} (hl : l ≤ r) (hu : r ≤ u) :
    min (l*s) (u*s) ≤ r*s ∧ r*s ≤ max (l*s) (u*s) := by
  rcases le_total 0 s with hp|hn
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hp),
      (mul_le_mul_of_nonneg_right hu hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hn),
      (mul_le_mul_of_nonpos_right hl hn).trans (le_max_left _ _)⟩

theorem Has.product (ha : a.Has x) (hb : b.Has y) :
    (low a b : ℝ) ≤ (scale : ℝ)*x*(scale*y) ∧
    (scale : ℝ)*x*(scale*y) ≤ high a b := by
  have h := linear (s := (scale : ℝ)*y) ha.1 ha.2
  have hl := linear (s := (a.lo : ℝ)) hb.1 hb.2
  have hu := linear (s := (a.hi : ℝ)) hb.1 hb.2
  simp only [low, high, Int.cast_min, Int.cast_max, Int.cast_mul]
  simp only [mul_comm _ (a.lo : ℝ)] at hl
  simp only [mul_comm _ (a.hi : ℝ)] at hu
  exact ⟨(min_le_min hl.1 hu.1).trans h.1, h.2.trans (max_le_max hl.2 hu.2)⟩

theorem Has.mul (ha : a.Has x) (hb : b.Has y) : (a.mul b).Has (x*y) := by
  have hs := scale_real
  have hd (i : ℤ) : (↑(i / scale) : ℝ) * scale ≤ i := by
    exact_mod_cast Int.ediv_mul_le i scale_pos.ne'
  obtain ⟨hl,hu⟩ := ha.product hb
  have hp := hd (-high a b)
  rw [Int.cast_neg] at hp
  unfold Has Band.mul
  simp only [Int.cast_neg]
  constructor
  · apply le_of_mul_le_mul_right _ hs
    linarith only [hd (low a b), hl]
  · apply le_of_mul_le_mul_right _ hs
    linarith only [hp, hu]

theorem Has.positive (ha : a.Has x) (h : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_right ((Int.cast_pos.mpr h).trans_le ha.1) scale_real.le

theorem Has.between (ha : a.Has x) (l u : ℤ) (hl : l ≤ a.lo) (hu : a.hi ≤ u) :
    (l : ℝ)/scale ≤ x ∧ x ≤ u/(scale : ℝ) := by
  rw [div_le_iff₀ scale_real, le_div_iff₀ scale_real, mul_comm x]
  exact ⟨(Int.cast_le.mpr hl).trans ha.1, ha.2.trans (Int.cast_le.mpr hu)⟩

end Band
end KerrGaps.Enclosure
