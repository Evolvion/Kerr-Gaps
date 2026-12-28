import KerrGaps.Join
import KerrGaps.Matching

/-!
# Translating local rate tests into inequalities on the spin quadrupole

This module isolates the transport implications. SourceBounds and
SpinSources discharge the polynomial hypotheses in Lean. HartleBounds
gives the conclusions and their stellar inputs.
-/

namespace KerrGaps.Quadrupole

open Set Filter Matching
open scoped Topology

/-- The measured source is affine in the tidal variable θ. The upper
endpoint can be tested after clearing its positive denominator. -/
theorem affine_positive {p₀ p₁ θ d m : ℝ} (hd : 0 < d)
    (ht : 0 ≤ θ) (hm : d * θ ≤ m)
    (h₀ : 0 < p₀) (h₁ : 0 < d*p₀ + m*p₁) : 0 < p₀ + θ*p₁ := by
  rcases le_total 0 p₁ with hp | hp
  · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg ht hp)
  · apply pos_of_mul_pos_right _ hd.le
    linarith only [h₁, mul_le_mul_of_nonpos_right hm hp]

/-- At fixed radius a certificate gives two scaled endpoint inequalities.
The factors d,m are 2β²ρ² and (9−14β²)(1+β)² in the general box.
They may also be 1 and 15/2 for the pressure estimate. -/
structure Box where
  w : ℝ
  p₀ : ℝ
  p₁ : ℝ
  θ : ℝ
  d : ℝ
  m : ℝ

noncomputable def Box.source (b : Box) : ℝ := b.w * (b.p₀ + b.θ*b.p₁)

structure Endpoints (b : Box) : Prop where
  weight : 0 < b.w
  scale : 0 < b.d
  lo : 0 ≤ b.θ
  hi : b.d * b.θ ≤ b.m
  left : 0 < b.p₀
  right : 0 < b.d*b.p₀ + b.m*b.p₁

theorem Endpoints.positive {b : Box} (c : Endpoints b) : 0 < b.source :=
  mul_pos c.weight (affine_positive c.scale c.lo c.hi c.left c.right)

variable {R : ℝ} {e k : ℝ → ℝ} {r : ℝ → Box} {x : Surface}

/-- Independent of which of the three exterior levels was used.
Here e denotes Qp minus the comparison level, k denotes LQ/A and
the box specifies the inhomogeneous part of the rate after division by A. -/
structure Transport (e k : ℝ → ℝ) (r : ℝ → Box) (R : ℝ) : Prop where
  gap : ContinuousOn e (Iic R)
  coeff : ContinuousOn k (Iic R)
  rate : ∀ t < R, HasDerivWithinAt e (k t * e t + (r t).source) (Ici t) t
  center : Tendsto e atBot (𝓝 0)
  damping : ∀ᶠ t in atBot, k t ≤ 0
  checks : ∀ t < R, Endpoints (r t)

theorem Transport.positive (h : Transport e k r R) : 0 < e R := by
  apply Comparison.from_center h.gap h.coeff h.rate h.center
  · exact (h.damping.and (eventually_lt_atBot R)).mono
      (fun t ht => ⟨ht.1, (h.checks t ht.2).positive⟩)
  · exact fun t ht => (h.checks t ht).positive.le

/-- The joint result uses the full surface level including the tide. -/
theorem joint (p : Admissible x) (h : Transport e k r R)
    (hs : e R = x.Qp - x.jointLevel (9/2000)) :
    1 + x.Lambda / x.Ibar^2 + 9/2000 < x.Qbar := by
  exact joint_bound p (sub_pos.mp (hs ▸ h.positive : 0 < x.Qp - x.jointLevel (9/2000)))

/-- The varying level cannot dip below its baseline at the surface. -/
theorem unrestricted (p : Admissible x) (h : Transport e k r R) (β : ℝ)
    (hs : e R = x.Qp - x.bareLevel (63/10000 + 160*(max (β-17/25) 0)^4)) :
    10063/10000 < x.Qbar := by
  have he := h.positive
  rw [hs] at he
  have hb := spin_bound p (sub_pos.mp he)
  linarith only [hb, show 0 ≤ (max (β-17/25) 0)^4 by positivity]

/-- The pressure estimate uses a different, smaller box in the endpoint tests. -/
theorem pressure (p : Admissible x) (h : Transport e k r R)
    (hs : e R = x.Qp - x.bareLevel (1/20)) : 21/20 < x.Qbar := by
  have he := h.positive
  rw [hs] at he
  linarith only [spin_bound p (sub_pos.mp he)]

/-- On the mean-density ceiling the vacuum surface is on the outer side. -/
theorem outer_surface {a t : ℝ} (ha : 1 < a) (ht : 0 ≤ t)
    (hu : t ≤ (a+1)/2) (hv : a^2 - t^2 = 1) : a ≤ 5/3 := by
  apply le_of_sub_nonpos
  apply nonpos_of_mul_nonpos_right _ (show 0 < a+1 by linarith)
  nlinarith only [hv, pow_le_pow_left₀ ht hu 2]

/-- The sharp level follows from its two rate inequalities and matching.
Both branches may be visited repeatedly. The initial sphere is any finite
one in the positive center neighborhood of the outer comparison. -/
theorem uniform {a t δ : ℝ} {A u v : ℝ → ℝ} (p : Admissible x)
    (haR : a ≤ R) (hc : ContinuousOn A (Icc a R)) (hk : ContinuousOn k (Icc a R))
    (hu : ContinuousOn u (Icc a R ∩ A ⁻¹' Iic (5/3)))
    (hv : ContinuousOn v (Icc a R ∩ A ⁻¹' Ici (5/3)))
    (seam : ∀ y ∈ Icc a R, A y = 5/3 → u y = v y)
    (outer : ∀ y ∈ Ico a R, A y ≤ 5/3 →
      ∃ d ≥ k y * u y, HasDerivWithinAt u d (Ici y ∩ A ⁻¹' Iic (5/3)) y)
    (inner : ∀ y ∈ Ico a R, 5/3 ≤ A y →
      ∃ d ≥ k y * v y, HasDerivWithinAt v d (Ici y ∩ A ⁻¹' Ici (5/3)) y)
    (low : A a ≤ 5/3) (seed : 0 < u a)
    (hR : 1 < A R) (ht : 0 ≤ t) (hcap : t ≤ (A R+1)/2)
    (hmatch : (A R)^2 - t^2 = 1) (hs : u R = x.Qp - x.bareLevel δ) :
    1 + δ < x.Qbar := by
  have init : 0 < if A a ≤ 5/3 then u a else v a := by rwa [ite_eq_left low]
  have h := Join.joined haR hc hk hu hv seam outer inner init
  rw [ite_eq_left (outer_surface hR ht hcap hmatch), hs] at h
  exact spin_bound p (sub_pos.mp h)

end KerrGaps.Quadrupole
