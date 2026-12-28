import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Exact sign certificates on a positive orthant

The projective form of the Bernstein test replaces x in [0,1) by t/(1+t).
After clearing positive denominators we need only ordinary nonnegative
power coefficients and a positive constant term. Nested coefficient lists
allow the kernel to check the actual integers in three variables. No
interpolation table or external computation enters the implication.
-/

namespace KerrGaps.Orthant

class Coeff (α : Type) where
  num : ℤ → α
  plus : α → α → α
  times : α → α → α
  nn : α → Bool
  pos : α → Bool

open Coeff

variable {α : Type} [Coeff α]

structure Realizes (ev : α → ℝ) : Prop where
  num_eq : ∀ i, ev (num i) = (i : ℝ)
  plus_eq : ∀ a b, ev (plus a b) = ev a + ev b
  times_eq : ∀ a b, ev (times a b) = ev a * ev b
  nonneg : ∀ a, nn a = true → 0 ≤ ev a
  positive : ∀ a, pos a = true → 0 < ev a

instance : Coeff ℤ := ⟨id, (· + ·), (· * ·), (fun i => decide (0 ≤ i)), (fun i => decide (0 < i))⟩

theorem integers : Realizes (fun a : ℤ => (a : ℝ)) where
  num_eq _ := rfl
  plus_eq := Int.cast_add
  times_eq := Int.cast_mul
  nonneg a h := by
    have ha : 0 ≤ a := of_decide_eq_true h
    exact_mod_cast ha
  positive a h := Int.cast_pos.mpr (of_decide_eq_true h)

/-- Coefficients are stored in ascending degree. -/
def add : List α → List α → List α
  | [], l => l
  | l, [] => l
  | a::l, b::r => plus a b :: add l r

def mul : List α → List α → List α
  | [], _ => []
  | a::l, r => add (r.map (times a)) (num 0 :: mul l r)

instance : Coeff (List α) where
  num n := [num n]
  plus := add
  times := mul
  nn l := l.all nn
  pos
    | [] => false
    | a :: l => pos a && l.all nn

noncomputable def horner (ev : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a::l => ev a + x * horner ev x l

namespace Realizes

variable {ev : α → ℝ} (h : Realizes ev) (x : ℝ)

include h

theorem constant (i : ℤ) : horner ev x (num i) = i := by
  change horner ev x [num i] = _
  rw [horner, horner, h.num_eq, mul_zero, add_zero]

theorem sum (l r : List α) :
    horner ev x (add l r) = horner ev x l + horner ev x r := by
  induction l generalizing r with
  | nil => simp [add, horner]
  | cons a l ih =>
    cases r with
    | nil => simp [add, horner]
    | cons b r =>
      rw [add, horner, h.plus_eq, ih, horner, horner]
      ring

theorem scale (a : α) (r : List α) :
    horner ev x (r.map (times a)) = ev a * horner ev x r := by
  induction r with
  | nil => simp [horner]
  | cons b r ih =>
    rw [List.map_cons, horner, h.times_eq, ih, horner]
    ring

theorem product (l r : List α) :
    horner ev x (mul l r) = horner ev x l * horner ev x r := by
  induction l with
  | nil => simp [mul, horner]
  | cons a l ih =>
    rw [mul, h.sum, h.scale, horner, h.num_eq, ih, horner, Int.cast_zero]
    ring

theorem list_nonneg (hx : 0 ≤ x) (l : List α) (hl : l.all nn = true) :
    0 ≤ horner ev x l := by
  induction l with
  | nil => rw [horner]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [horner]
    exact add_nonneg (h.nonneg a hl.1) (mul_nonneg hx (ih hl.2))

theorem lift (hx : 0 ≤ x) : Realizes (horner ev x) where
  num_eq := h.constant x
  plus_eq := h.sum x
  times_eq := h.product x
  nonneg := h.list_nonneg x hx
  positive l hl := by
    cases l with
    | nil => cases hl
    | cons a l =>
      change (pos a && l.all nn) = true at hl
      rw [Bool.and_eq_true] at hl
      rw [horner]
      exact add_pos_of_pos_of_nonneg (h.positive a hl.1)
        (mul_nonneg hx (h.list_nonneg x hx l hl.2))

end Realizes

abbrev Poly := List (List (List ℤ))

/-- The longest coordinate is innermost. -/
noncomputable def eval (s u v : ℝ) : Poly → ℝ :=
  horner (horner (horner (fun a : ℤ => (a : ℝ)) s) u) v

theorem sound {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Realizes (eval s u v) :=
  ((integers.lift s hs).lift u hu).lift v hv

inductive Expr
  | s | u | v | lit (n : ℤ)
  | sum (a b : Expr) | prod (a b : Expr)

namespace Expr

instance (n : ℕ) : OfNat Expr n := ⟨lit n⟩
instance : Add Expr := ⟨sum⟩
instance : Mul Expr := ⟨prod⟩
instance : Neg Expr := ⟨fun a => prod (lit (-1)) a⟩
instance : Sub Expr := ⟨fun a b => sum a (-b)⟩

def expand : Expr → Poly
  | s => [[[0,1]]]
  | u => [[[0],[1]]]
  | v => [[[0]],[[1]]]
  | lit i => num i
  | sum a b => plus a.expand b.expand
  | prod a b => times a.expand b.expand

noncomputable def atPoint (x y z : ℝ) : Expr → ℝ
  | s => x
  | u => y
  | v => z
  | lit n => (n : ℝ)
  | sum a b => atPoint x y z a + atPoint x y z b
  | prod a b => atPoint x y z a * atPoint x y z b

theorem expansion {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (a : Expr) : eval x y z a.expand = atPoint x y z a := by
  have h := sound hx hy hz
  induction a with
  | s | u | v => simp [expand, eval, horner, atPoint]
  | lit n => exact h.num_eq n
  | sum a b ha hb => rw [expand, atPoint, h.plus_eq, ha, hb]
  | prod a b ha hb => rw [expand, atPoint, h.times_eq, ha, hb]

theorem certificate {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a : Expr} (ha : pos a.expand = true) : 0 < atPoint x y z a := by
  rw [← expansion hx hy hz]
  exact (sound hx hy hz).positive _ ha

end Expr
end KerrGaps.Orthant
