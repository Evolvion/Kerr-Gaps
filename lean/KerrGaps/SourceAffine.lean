import KerrGaps.SourceDomain

/-!
# Interpolation in the two exterior data

Affinity is proved for the polynomials, including the derivative term in
the inner sector. This closes the gap between each finite corner test and
a uniform inequality throughout the exterior rectangle.
-/

namespace KerrGaps.Source
open Poly

def Flat (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s a b c d : ℝ, f (a+s*(c-a)) (b+s*(d-b)) =
    f a b + s*(f c d - f a b)

variable {f g : ℝ → ℝ → ℝ} {β ρ X : ℝ} {i : End}

theorem Flat.segment (h : Flat f) {s a b c d : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (l : 0 < f a b) (r : 0 < f c d) :
    0 < f (a+s*(c-a)) (b+s*(d-b)) := by
  rw [h]
  rcases le_total (f a b) (f c d) with e | e
  · exact add_pos_of_pos_of_nonneg l (mul_nonneg hs (sub_nonneg.mpr e))
  · linarith only [r, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr e)]

theorem Flat.along (h : Flat f) {a L x : ℝ}
    (hL : 0 < L) (hx : 0 ≤ x) (hxl : x ≤ L)
    (l : 0 < f 0 a) (r : 0 < f L a) : 0 < f x a := by
  have q := h.segment (div_nonneg hx hL.le) ((div_le_one hL).mpr hxl) l r
  simpa [div_mul_cancel₀ _ hL.ne'] using q

theorem Flat.rectangle (h : Flat f) {a b L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ H)
    (l : 0 < f 0 0) (r : 0 < f L 0) (u : 0 < f 0 H) (v : 0 < f L H) :
    0 < f a b := by
  have q := h.segment (div_nonneg hb.1 hH.le) ((div_le_one hH).mpr hb.2)
    (h.along hL ha.1 ha.2 l r) (h.along hL ha.1 ha.2 u v)
  simpa [div_mul_cancel₀ _ hH.ne'] using q

theorem flat_P₀ (j : Level) (c ρ X : ℝ) : Flat (P₀ j c ρ X) := by
  intro s a b u v
  unfold P₀ e₀
  ring

theorem flat_P₁ (j : Level) (c ρ X : ℝ) : Flat (P₁ j c ρ X) := by
  intro s a b u v
  unfold P₁ e₁
  ring

theorem Flat.endpoint (p : Flat f) (q : Flat g) (i : End) (β ρ : ℝ) :
    Flat (fun x y => Source.endpoint i β ρ (f x y) (g x y)) := by
  intro s a b c d
  dsimp only
  rw [p, q]
  cases i <;> unfold Source.endpoint <;> ring

theorem flat_fixed (j : Level) (i : End) (β ρ X : ℝ) : Flat (fixed j i β ρ X) :=
  (flat_P₀ j (compact β) ρ X).endpoint (flat_P₁ j (compact β) ρ X) i β ρ

theorem Flat.scaled (f₀ : Flat f) (u v w l : ℝ) :
    Flat (fun x y => u*f (v*x) (v*y) - w*x-l*y) := by
  intro s a b c d
  dsimp only
  have q := f₀ s (v*a) (v*b) (v*c) (v*d)
  rw [show v*(a+s*(c-a)) = v*a+s*(v*c-v*a) by ring,
      show v*(b+s*(d-b)) = v*b+s*(v*d-v*b) by ring, q]
  ring

theorem flat_inner₀ (β ρ X : ℝ) : Flat (inner₀ β ρ X) := by
  unfold inner₀
  simpa only [zero_mul, sub_zero] using
    (flat_P₀ .bare (compact β) ρ X).scaled (1-ρ) (delta β) (correction β ρ X) 0

theorem flat_inner₁ (β ρ X : ℝ) : Flat (inner₁ β ρ X) := by
  unfold inner₁
  simpa only [zero_mul, sub_zero] using
    (flat_P₁ .bare (compact β) ρ X).scaled (1-ρ) (delta β) 0 (correction β ρ X*ρ^2)

theorem flat_inner (i : End) (β ρ X : ℝ) : Flat (inner i β ρ X) :=
  (flat_inner₀ β ρ X).endpoint (flat_inner₁ β ρ X) i β ρ

theorem Chart.uniform {B : Sector} (b : Chart B β ρ X)
    (pass : Pass (trial B i) B.maxL B.maxH)
    (ml : 0 < (B.maxL : ℝ)) (mh : 0 < (B.maxH : ℝ))
    {L H : ℝ} (hl : 0 ≤ L ∧ L ≤ B.maxL / (B.denom : ℝ))
    (hh : 0 ≤ H ∧ H ≤ B.maxH / (B.denom : ℝ)) :
    0 < fixed B.kind i β ρ X L H := by
  refine (flat_fixed _ _ _ _ _).rectangle (div_pos ml b.denom) (div_pos mh b.denom)
    hl hh ?_ ?_ ?_ (b.corner pass.2.2.2)
  · simpa only [Int.cast_zero, zero_div] using b.corner pass.1
  · simpa only [Int.cast_zero, zero_div] using b.corner pass.2.1
  · simpa only [Int.cast_zero, zero_div] using b.corner pass.2.2.1

theorem High.uniform (b : High β ρ X)
    (h₀ : Pass (highTrial 0 i) 5725 3723) (h₁ : Pass (highTrial 1 i) 5725 3723)
    (h₂ : Pass (highTrial 2 i) 5725 3723) (h₃ : Pass (highTrial 3 i) 5725 3723)
    {V H : ℝ} (hv : 0 ≤ V ∧ V ≤ 229/40) (hh : 0 ≤ H ∧ H ≤ 3723/1000) :
    0 < inner i β ρ X V H := by
  obtain ⟨j,l,r,p⟩ := b.segment i h₀ h₁ h₂ h₃
  refine (flat_inner _ _ _ _).rectangle (by norm_num : (0:ℝ) < 229/40)
    (by norm_num : (0:ℝ) < 3723/1000) hv hh ?_ ?_ ?_ ?_
  · convert b.corner l r p.1 using 2 <;> norm_num
  · convert b.corner l r p.2.1 using 2 <;> norm_num
  · convert b.corner l r p.2.2.1 using 2; norm_num
  · convert b.corner l r p.2.2.2 using 2; norm_num

end KerrGaps.Source
