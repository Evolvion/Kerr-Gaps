import KerrGaps.Band

/-!
# Polynomials with interval coefficients

The enclosure relation is pointwise. Repeated occurrences of a coefficient
need not be independent. Expansion precedes interval evaluation so that the
large cancellations in the reference ODE remain visible to the kernel.
-/

namespace KerrGaps.Enclosure

instance : Orthant.Coeff Band where
  num := Band.point
  plus := Band.add
  times := Band.mul
  nn a := decide (0 ≤ a.lo)
  pos a := decide (0 < a.lo)

def Covers (x : ℝ) : List Band → ℝ → Prop
  | [], v => v = 0
  | a::r, v => ∃ c t, a.Has c ∧ Covers x r t ∧ v = c+x*t

def eval (x : Band) : List Band → Band
  | [] => Band.point 0
  | a::r => a.add (x.mul (eval x r))

namespace Covers

variable {x u v : ℝ} {a : Band} {p q : List Band}

theorem cons (ha : a.Has u) (hp : Covers x p v) :
    Covers x (a::p) (u+x*v) := ⟨u,v,ha,hp,rfl⟩

theorem single (ha : a.Has u) : Covers x [a] u :=
  ⟨u,0,ha,rfl,by ring⟩

theorem sum (hp : Covers x p u) (hq : Covers x q v) :
    Covers x (Orthant.add p q) (u+v) := by
  induction p generalizing q u v with
  | nil =>
    change u = 0 at hp
    simpa [Orthant.add, hp] using hq
  | cons a p ih =>
    cases q with
    | nil =>
      change v = 0 at hq
      simpa [Orthant.add, hq] using hp
    | cons b q =>
      obtain ⟨c,t,hc,ht,rfl⟩ := hp
      obtain ⟨d,w,hd,hw,rfl⟩ := hq
      rw [Orthant.add]
      exact ⟨_,_,hc.add hd,ih ht hw,by ring⟩

theorem scale (ha : a.Has u) (hp : Covers x p v) :
    Covers x (p.map (Orthant.Coeff.times a)) (u*v) := by
  induction p generalizing v with
  | nil =>
    change v = 0 at hp
    change u*v = 0
    rw [hp, mul_zero]
  | cons b p ih =>
    obtain ⟨d,t,hd,ht,rfl⟩ := hp
    rw [List.map_cons]
    exact ⟨_,_,ha.mul hd,ih ht,by ring⟩

theorem prod (hp : Covers x p u) (hq : Covers x q v) :
    Covers x (Orthant.mul p q) (u*v) := by
  induction p generalizing u with
  | nil =>
    change u = 0 at hp
    change u*v = 0
    rw [hp,zero_mul]
  | cons a p ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := hp
    rw [Orthant.mul]
    have hh := sum (scale hc hq) (cons Band.zero (ih ht))
    convert hh using 1
    ring

theorem range {i : Band} (hp : Covers x p v) (hx : i.Has x) : (eval i p).Has v := by
  induction p generalizing v with
  | nil =>
    change v = 0 at hp
    rw [hp]
    exact Band.zero
  | cons a p ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := hp
    exact hc.add (hx.mul (ih ht))

end Covers

def corner : Band := ⟨0,333333333333333333333333333334⟩

theorem corner_has {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/3) : corner.Has x := by
  norm_num [Band.Has, corner, scale]
  constructor <;> linarith

def halves (i : Band) : Band × Band :=
  let m := (i.lo+i.hi)/2
  (⟨i.lo,m⟩,⟨m,i.hi⟩)

theorem split {i : Band} {x : ℝ} (hi : i.Has x) :
    (halves i).1.Has x ∨ (halves i).2.Has x := by
  rcases le_total ((scale : ℝ)*x) (↑((i.lo+i.hi)/2) : ℝ) with h|h
  · exact Or.inl ⟨hi.1,h⟩
  · exact Or.inr ⟨h,hi.2⟩

def good (p : List Band) (i : Band) : ℕ → Bool
  | 0 => decide (0 < (eval i p).lo)
  | n+1 => if 0 < (eval i p).lo then true else
      good p (halves i).1 n && good p (halves i).2 n

theorem positive {p : List Band} {x v : ℝ} (hp : Covers x p v)
    {i : Band} (hi : i.Has x) {n : ℕ} (h : good p i n = true) : 0 < v := by
  induction n generalizing i with
  | zero => exact (hp.range hi).positive (of_decide_eq_true h)
  | succ n ih =>
    rw [good] at h
    split at h
    · exact (hp.range hi).positive ‹_›
    · rw [Bool.and_eq_true] at h
      rcases split hi with h'|h'
      · exact ih h' h.1
      · exact ih h' h.2

inductive Expr (α : Type)
  | atom (a : α)
  | lit (n : ℤ)
  | add (a b : Expr α)
  | mul (a b : Expr α)

namespace Expr

variable {α : Type}

instance (n : ℕ) : OfNat (Expr α) n := ⟨lit n⟩
instance : Add (Expr α) := ⟨add⟩
instance : Mul (Expr α) := ⟨mul⟩
instance : Neg (Expr α) := ⟨fun a => mul (lit (-1)) a⟩
instance : Sub (Expr α) := ⟨fun a b => add a (-b)⟩

def expand (p : α → List Band) : Expr α → List Band
  | atom a => p a
  | lit n => [Band.point n]
  | add a b => Orthant.add (expand p a) (expand p b)
  | mul a b => Orthant.mul (expand p a) (expand p b)

noncomputable def val (f : α → ℝ) : Expr α → ℝ
  | atom a => f a
  | lit n => (n : ℝ)
  | add a b => val f a + val f b
  | mul a b => val f a * val f b

theorem sound {x : ℝ} {p : α → List Band} {f : α → ℝ}
    (h : ∀ a, Covers x (p a) (f a)) (e : Expr α) : Covers x (expand p e) (val f e) := by
  induction e with
  | atom a => exact h a
  | lit n => exact Covers.single (Band.integer n)
  | add a b ha hb => exact ha.sum hb
  | mul a b ha hb => exact ha.prod hb

variable {f : α → ℝ}
theorem plus (a b : Expr α) : val f (a+b) = val f a + val f b := rfl
theorem times (a b : Expr α) : val f (a*b) = val f a * val f b := rfl
theorem neg (a : Expr α) : val f (-a) = -val f a := by
  change ((-1 : ℤ) : ℝ) * val f a = _
  simp

theorem minus (a b : Expr α) : val f (a-b) = val f a - val f b := by
  change val f a + val f (-b) = _
  rw [neg, sub_eq_add_neg]

end Expr
end KerrGaps.Enclosure
