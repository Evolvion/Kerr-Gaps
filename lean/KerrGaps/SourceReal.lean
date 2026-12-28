import KerrGaps.SourcePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real quadrupole sources and their exact integer representatives

In the two constant-level sources the arguments L and H stand for
δ Vₑ and δ Hₑ. The inner correction instead takes Vₑ and Hₑ directly.
The denominator in each change of coordinates is proved positive.
-/

noncomputable section
namespace KerrGaps.Source

open Orthant
open Poly (End)

def compact (β : ℝ) : ℝ := 2*β/(1+β)^2

def N (w : Row) (c X : ℝ) : ℝ :=
  let y := 6-X
  w.a₀*y^2 + w.b₀*y + w.d₀ + c*(w.a₁*y^2 + w.b₁*y + w.d₁)
    + c^2*(w.a₂*y^2+w.b₂*y) + c^3*w.a₃*y^2

def E (c ρ X : ℝ) : ℝ :=
  4*c*X+16*(1-2*c)*(2+ρ)-8*c*(1-ρ)

def e₀ (c ρ X L H : ℝ) : ℝ :=
  -(E c ρ X)*L+2*X*(1+ρ)*(4*(1-2*c)*L-H)

def e₁ (c ρ X L H : ℝ) : ℝ :=
  -(E c ρ X)*ρ^2*H+2*X*(1+ρ)*(-(1-2*c)*L+ρ^2*(-2*(1-2*c)*L+(3-7*c)*H))

def pref (j : Level) (c X : ℝ) : ℝ :=
  match j with
  | .joint => 15*X
  | .bare => 5*c*X

def P₀ (j : Level) (c ρ X L H : ℝ) : ℝ :=
  8*(1-2*c)*(N (row j 0) c X + ρ*N (row j 1) c X) + pref j c X*e₀ c ρ X L H

def P₁ (j : Level) (c ρ X L H : ℝ) : ℝ :=
  8*(1-2*c)*((1+ρ)*N (row j 2) c X + ρ^2*(N (row j 3) c X + ρ*N (row j 4) c X))
    + pref j c X*e₁ c ρ X L H

def delta (β : ℝ) : ℝ := 63/10000+160*(β-17/25)^4

def correction (β ρ X : ℝ) : ℝ :=
  5*compact β*(640*(β-17/25)^3)*β*((1-β)/(1+β))*(1-2*ρ^2)*X^2

def inner₀ (β ρ X V H : ℝ) : ℝ :=
  (1-ρ)*P₀ .bare (compact β) ρ X (delta β*V) (delta β*H) - correction β ρ X*V

def inner₁ (β ρ X V H : ℝ) : ℝ :=
  (1-ρ)*P₁ .bare (compact β) ρ X (delta β*V) (delta β*H) - correction β ρ X*ρ^2*H

def endpoint (i : End) (β ρ p q : ℝ) : ℝ :=
  match i with
  | .zero => p
  | .weighted => 2*β^2*ρ^2*p+(9-14*β^2)*(1+β)^2*q
  | .pressure => p+15/2*q

def fixed (j : Level) (i : End) (β ρ X L H : ℝ) : ℝ :=
  endpoint i β ρ (P₀ j (compact β) ρ X L H) (P₁ j (compact β) ρ X L H)

def inner (i : End) (β ρ X V H : ℝ) : ℝ :=
  endpoint i β ρ (inner₀ β ρ X V H) (inner₁ β ρ X V H)

namespace Scale

variable {x y z : ℝ}
local notation "φ" => Expr.atPoint x y z

theorem lit (n : ℤ) : φ (.lit n) = n := rfl
theorem plus (a b : Expr) : φ (a+b) = φ a + φ b := rfl
theorem times (a b : Expr) : φ (a*b) = φ a * φ b := rfl
theorem neg (a : Expr) : φ (-a) = -φ a := by
  change ((-1 : ℤ) : ℝ) * φ a = _
  simp

theorem minus (a b : Expr) : φ (a-b) = φ a - φ b := by
  change φ a + φ (-b) = _
  rw [neg, sub_eq_add_neg]

variable {C a K r w Xn t L H e n d : Expr} {c ρ X V h β : ℝ}

theorem N_eq (g : Row) (hc : φ C = φ a*c) (hx : φ Xn = φ t*X) :
    φ (Poly.N g C a Xn t) = (φ a)^3 * (φ t)^2 * N g c X := by
  simp only [Poly.N, plus, minus, times, lit, hc, hx, N]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem E_eq (hc : φ C = φ a*c) (hk : φ K = φ a*(1-2*c))
    (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X) :
    φ (Poly.E C K r w Xn t) = φ a * φ w * φ t * E c ρ X := by
  simp only [Poly.E, plus, minus, times, hc, hk, hr, hx, E]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem e₀_eq (hc : φ C = φ a*c) (hk : φ K = φ a*(1-2*c))
    (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = φ e*V) (hh : φ H = φ e*h) :
    φ (Poly.e₀ C a K r w Xn t L H) = φ a * φ w * φ t * φ e * e₀ c ρ X V h := by
  unfold Poly.e₀
  rw [plus, times, neg, E_eq hc hk hr hx]
  simp only [plus, minus, times, hk, hr, hx, hl, hh, e₀]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem e₁_eq (hc : φ C = φ a*c) (hk : φ K = φ a*(1-2*c))
    (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = φ e*V) (hh : φ H = φ e*h) :
    φ (Poly.e₁ C a K r w Xn t L H) = φ a * (φ w)^3 * φ t * φ e * e₁ c ρ X V h := by
  unfold Poly.e₁
  rw [plus, times, times, times, neg, E_eq hc hk hr hx]
  simp only [plus, minus, times, neg, hc, hk, hr, hx, hl, hh, e₁]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem pref_eq (j : Level) (hc : φ C = φ a*c) (hx : φ Xn = φ t*X) :
    φ (Poly.pref j C a Xn) = (φ a)^3 * φ t * pref j c X := by
  cases j <;> simp only [Poly.pref, times, hc, hx, pref] <;> norm_num [OfNat.ofNat, Expr.atPoint] <;> ring

theorem P₀_eq (j : Level) (hc : φ C = φ a*c) (hk : φ K = φ a*(1-2*c))
    (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = φ e*V) (hh : φ H = φ e*h) :
    φ (Poly.P₀ j C a K r w Xn t L H e) =
      ((φ a)^4*(φ t)^2*φ w*φ e) * P₀ j c ρ X V h := by
  simp only [Poly.P₀, plus, times, N_eq _ hc hx, pref_eq j hc hx, e₀_eq hc hk hr hx hl hh,
    hr, hk, P₀]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem P₁_eq (j : Level) (hc : φ C = φ a*c) (hk : φ K = φ a*(1-2*c))
    (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = φ e*V) (hh : φ H = φ e*h) :
    φ (Poly.P₁ j C a K r w Xn t L H e) =
      ((φ a)^4*(φ t)^2*φ w*φ e) * (φ w)^2 * P₁ j c ρ X V h := by
  simp only [Poly.P₁, plus, times, N_eq _ hc hx, pref_eq j hc hx, e₁_eq hc hk hr hx hl hh,
    hr, hk, P₁]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring


/-- The β chart simultaneously clears c and 1−2c. -/
theorem chart (hn : φ n = φ d*β) (hb : 0 ≤ β) :
    φ (2*n*d) = φ ((d+n)*(d+n))*compact β ∧
    φ ((d-n)*(d-n)) = φ ((d+n)*(d+n))*(1-2*compact β) := by
  simp only [plus, times, minus, hn, compact]
  norm_num [OfNat.ofNat, Expr.atPoint]
  have h : 0 < 1+β := by positivity
  constructor <;> field_simp
  ring

/-- Both upper θ endpoints use the same common multiplier for the pair
(p,q), except that q has two further powers of the ρ denominator. -/
theorem test_pos (i : End) {p q : Expr} {P Q G : ℝ}
    (hn : φ n = φ d*β) (hr : φ r = φ w*ρ)
    (hd : 0 < φ d) (hw : 0 < φ w) (hG : 0 < G)
    (hp : φ p = G * P) (hq : φ q = G * (φ w)^2 * Q)
    (good : 0 < φ (Poly.test i n d r w p q)) :
    0 < endpoint i β ρ P Q := by
  cases i with
  | zero =>
    change 0 < φ p at good
    rw [hp] at good
    exact pos_of_mul_pos_right good hG.le
  | weighted =>
    have h : φ (Poly.test .weighted n d r w p q) =
        G*(φ d)^4*(φ w)^2 * endpoint .weighted β ρ P Q := by
      simp only [Poly.test, plus, minus, times, hn, hr, hp, hq, endpoint]
      norm_num [OfNat.ofNat, Expr.atPoint]
      ring
    rw [h] at good
    exact pos_of_mul_pos_right good (by positivity)
  | pressure =>
    have h : φ (Poly.test .pressure n d r w p q) =
        2*G*(φ w)^2 * endpoint .pressure β ρ P Q := by
      simp only [Poly.test, plus, times, hp, hq, endpoint]
      norm_num [OfNat.ofNat, Expr.atPoint]
      ring
    rw [h] at good
    exact pos_of_mul_pos_right good (by positivity)

theorem base_pos (hn : φ n = φ d*β) (hb : 0 ≤ β) (hd : 0 < φ d)
    (hw : 0 < φ w) (ht : 0 < φ t) (he : 0 < φ e) :
    0 < (φ ((d+n)*(d+n)))^4*(φ t)^2*φ w*φ e := by
  simp only [times, plus, hn]
  positivity

theorem fixed_pos (j : Level) (i : End)
    (hn : φ n = φ d*β) (hb : 0 ≤ β) (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = φ e*V) (hh : φ H = φ e*h)
    (hd : 0 < φ d) (hw : 0 < φ w) (ht : 0 < φ t) (he : 0 < φ e)
    (good : 0 < φ (Poly.check j i n d r w Xn t L H e)) :
    0 < fixed j i β ρ X V h := by
  obtain ⟨hc, hk⟩ := chart hn hb
  exact test_pos i hn hr hd hw (base_pos hn hb hd hw ht he)
    (P₀_eq j hc hk hr hx hl hh) (P₁_eq j hc hk hr hx hl hh) good

theorem delta_eq (hn : φ n = φ d*β) :
    let a := 25*d
    let b := 25*n-17*d
    φ (63*a*a*a*a+1600000*b*b*b*b) = φ (10000*a*a*a*a)*delta β := by
  simp only [times, plus, minus, hn, delta]
  norm_num [OfNat.ofNat, Expr.atPoint]
  ring

theorem correction_eq (hn : φ n = φ d*β) (hb : 0 ≤ β) (hr : φ r = φ w*ρ)
    (hx : φ Xn = φ t*X) :
    let a := (d+n)*(d+n)
    let b := 25*n-17*d
    let l := 25*d
    let den := 10000*l*l*l*l
    φ (800000000*(2*n*d)*b*b*b*n*(d-n)*(d+n)*a*a*(w*w-2*r*r)*Xn*Xn) =
       (φ a)^4*(φ t)^2*(φ w)^2*φ den*correction β ρ X := by
  simp only [times, plus, minus, hn, hr, hx, compact, correction]
  norm_num [OfNat.ofNat, Expr.atPoint]
  have h : 0 < 1+β := by positivity
  field_simp
  ring

theorem lifted_pos (i : End)
    (hn : φ n = φ d*β) (hb : 0 ≤ β) (hr : φ r = φ w*ρ) (hx : φ Xn = φ t*X)
    (hl : φ L = 1000*V) (hh : φ H = 1000*h)
    (hd : 0 < φ d) (hw : 0 < φ w) (ht : 0 < φ t)
    (good : 0 < φ (Poly.lifted i n d r w Xn t L H)) :
    0 < inner i β ρ X V h := by
  let a := (d+n)*(d+n)
  let b := 25*n-17*d
  let l := 25*d
  let den := 10000*l*l*l*l
  let j := 63*l*l*l*l+1600000*b*b*b*b
  let D := 800000000*(2*n*d)*b*b*b*n*(d-n)*(d+n)*a*a*(w*w-2*r*r)*Xn*Xn
  have he : 0 < φ (1000*den) := by
    simp only [den, l, times]
    norm_num [OfNat.ofNat, Expr.atPoint]
    positivity
  have hδ : φ j = φ den*delta β := delta_eq hn
  have hD : φ D = (φ a)^4*(φ t)^2*(φ w)^2*φ den*correction β ρ X :=
    correction_eq hn hb hr hx
  have hL : φ (j*L) = φ (1000*den)*(delta β*V) := by
    rw [times, hδ, hl, times (a := 1000) (b := den)]
    norm_num [OfNat.ofNat, Expr.atPoint]
    ring
  have hH : φ (j*H) = φ (1000*den)*(delta β*h) := by
    rw [times, hδ, hh, times (a := 1000) (b := den)]
    norm_num [OfNat.ofNat, Expr.atPoint]
    ring
  obtain ⟨hc, hk⟩ := chart hn hb
  have hp := P₀_eq .bare hc hk hr hx hL hH
  have hq := P₁_eq .bare hc hk hr hx hL hH
  refine test_pos i hn hr hd hw (mul_pos (base_pos hn hb hd hw ht he) hw) ?_ ?_ good
  · rw [minus, times, minus, hr, hp, times (a := D) (b := L), hD, hl, times (a := 1000)]
    unfold inner₀
    dsimp only [a]
    norm_num [OfNat.ofNat, Expr.atPoint]
    ring
  · rw [minus, times, minus, hr, hq, times (a := D*r*r), times (a := D*r), times (a := D), hD, hh, hr, times (a := 1000)]
    unfold inner₁
    dsimp only [a]
    norm_num [OfNat.ofNat, Expr.atPoint]
    ring

end Scale
end KerrGaps.Source
end
