import KerrGaps.RatioFlow

/-!
# Inertia floor up to the vacuum surface

The regular variable e = 1 - 8c³ - 3H²/(1+bH) equals 2c³(i-4)
away from the center and vanishes at the center. If e were negative,
the projected equations would give it a strictly positive incoming
derivative. This avoids any assumption about the central limit of i.
-/

noncomputable section
namespace KerrGaps.Ratio

open Set Filter
open scoped Topology

section Estimate

variable {A V H c b t e : ℝ}

theorem vacuum_deficit (g : Geometry A V H c) (hb : 0 < b)
    (he : e = 1-8*c^3-residue H b) :
    c^3*rateI A V H c b V = 4*H^4*(3-2*H^2) - (4+6*H/V)*e := by
  have hh := g.posH
  have hv := g.pos
  have hf : 0 < 1-H^2 := by linarith only [g.idC, g.posC]
  have hv' : V = (1-H^2)/(2*H) :=
    (eq_div_iff (by positivity)).mpr (by linarith only [g.comp, g.idC])
  rw [vacuum_rateI g hb, he, g.idC, hv']
  field_simp
  ring

theorem rate_deficit (g : Geometry A V H c) (hb : 0 < b)
    (he : e = 1-8*c^3-residue H b) (hn : e < 0) (ht : 0 < t) (htv : t ≤ V) :
    -(6*H/V)*e < 2*c^3*rateI A V H c b t := by
  have hh := g.posH
  have hc := g.posC
  have hv := g.pos
  have h₀ : 0 < 3-2*H^2 := by linarith only [g.idC, hc]
  have h₁ : -(6*H/V)*e < c^3*rateI A V H c b V := by
    rw [vacuum_deficit g hb he]
    linarith only [hn, mul_pos (pow_pos hh 4) h₀]
  have h₂ : -(6*H/V)*e < 2*c^3*rateI A V H c b 0 := by
    rw [zero_rateI hv]
    linarith only [h₁, mul_pos (mul_pos (pow_pos hc 3) (partialI_pos hh hc hb)) hb]
  have h₃ : -(6*H/V)*e < 2*c^3*rateI A V H c b V := by
    linarith only [h₁, mul_neg_of_pos_of_neg (show 0 < 6*H/V by positivity) hn]
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr htv),
    mul_lt_mul_of_pos_left h₃ ht, congrArg (fun z => z*c^3) (affine_rateI A V H c b t)]

theorem deficit_positive (g : Geometry A V H c) (hb : 0 < b)
    (he : e = 1-8*c^3-residue H b) (hn : e < 0) (ht : 0 < t) (htv : t ≤ V) :
    0 < 3*H/V^2*(V^2-2*t^2)*e + 2*c^3*(V-t)*rateI A V H c b t := by
  have hh := g.posH
  have hv := g.pos
  have h₁ : 0 < 3*H/V^2*(V^2-2*t^2)*e + (V-t)*(-(6*H/V)*e) := by
    have h : 0 < 3*H*((V-t)^2+t^2)*(-e) := by
      have := neg_pos.mpr hn
      positivity
    field_simp
    linarith only [h]
  linarith only [h₁, mul_le_mul_of_nonneg_left (rate_deficit g hb he hn ht htv).le
    (sub_nonneg.mpr htv)]

end Estimate

namespace Profile

variable {R : ℝ} (p : Coupling.Star R)

/-- Extra geometric and central hypotheses for the surface comparison. -/
structure Regular : Prop where
  radius : 0 < R
  interior : ∀ x ∈ Ioo 0 R, p.t x < V p x
  surface : p.t R = V p R
  flux : Tendsto (fun x => p.T x / V p x^2) (𝓝[>] 0) (𝓝 0)

def deficit (x : ℝ) : ℝ := 1-8*c p x^3-residue (H p x) (p.b x)

variable {x : ℝ}

theorem continuous_A : ContinuousOn (A p) (Icc 0 R) := p.cs.sub continuousOn_const

theorem continuous_V : ContinuousOn (V p) (Icc 0 R) :=
  (((continuous_A p).pow 2).sub continuousOn_const).sqrt

theorem continuous_H : ContinuousOn (H p) (Icc 0 R) :=
  (continuous_A p).sub (continuous_V p)

theorem continuous_c : ContinuousOn (c p) (Icc 0 R) :=
  (continuous_H p).mul (continuous_V p)

theorem center : A p 0 = 1 ∧ V p 0 = 0 ∧ H p 0 = 1 ∧ c p 0 = 0 := by
  norm_num [A, V, H, c, p.s₀]

theorem continuous_residue :
    ContinuousOn (fun x => residue (H p x) (p.b x)) (Icc 0 R) := by
  have hd (z : ℝ) (hz : z ∈ Icc 0 R) : 1+p.b z*H p z ≠ 0 := by
    rcases hz.1.eq_or_lt with he | hp
    · rw [← he, p.b₀, (center p).2.2.1]
      norm_num
    · have hh := (geometry p ⟨hp, hz.2⟩).posH
      have hb := (dipole p ⟨hp, hz.2⟩).1
      positivity
  exact (continuousOn_const.mul ((continuous_H p).pow 2)).div
    (continuousOn_const.add (p.cb.mul (continuous_H p))) hd

theorem continuous_I : ContinuousOn (I p) (Ioc 0 R) := by
  have hn := continuousOn_const.sub (continuous_residue p)
    (f := fun _ => (1:ℝ))
  exact (hn.mono Ioc_subset_Icc_self).div
    ((continuousOn_const.mul ((continuous_c p).pow 3)).mono Ioc_subset_Icc_self)
    (fun z hz => by have hc := (geometry p hz).posC; exact (show 2*c p z^3 ≠ 0 by positivity))

theorem continuous_U : ContinuousOn (U p) (Ioc 0 R) :=
  ContinuousOn.comp (f := V p) (g := primitive) (t := Ici 0)
    (fun _ hx => (primitive_derivative hx).continuousAt.continuousWithinAt)
    ((continuous_V p).mono Ioc_subset_Icc_self) (fun _ hx => (geometry p hx).pos.le)

theorem continuous_L : ContinuousOn (L p) (Ioc 0 R) := by
  have hv := (continuous_V p).mono Ioc_subset_Icc_self
  have hy := (p.cT.mono Ioc_subset_Icc_self).div (hv.pow 2)
    (fun _ hx => pow_ne_zero _ (geometry p hx).pos.ne')
  have hn := ((continuousOn_const (c := (4:ℝ))).mul
    ((continuous_A p).mono Ioc_subset_Icc_self)).sub hy
  exact hn.div (continuousOn_const.mul ((hv.pow 5).sub ((continuous_U p).mul hn)))
    (fun z hz => by
      have g := geometry p hz
      exact (mul_pos (by norm_num : (0:ℝ) < 15) (g.kernel.den g.posA g.pos (posT p hz))).ne')

theorem continuous_deficit : ContinuousOn (deficit p) (Icc 0 R) :=
  (continuousOn_const.sub (continuousOn_const.mul ((continuous_c p).pow 3))).sub
    (continuous_residue p)

theorem deficit_center : deficit p 0 = 0 := by
  norm_num [deficit, (center p).2.2.2, (center p).2.2.1, p.b₀, residue]

theorem deficit_eq (hx : x ∈ Ioc 0 R) :
    deficit p x = 2*c p x^3*(I p x-4) := by
  have hc := (geometry p hx).posC
  unfold deficit I readI
  field_simp
  ring

theorem deriv_deficit (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (deficit p) (p.scale x *
      (3*H p x/V p x^2*(V p x^2-2*p.t x^2)*deficit p x +
        2*c p x^3*(V p x-p.t x)*iRate p x)) (Iic x) x := by
  have hv := (geometry p hx).pos
  have hd := (((deriv_c p hx).fun_pow 3).const_mul 2).fun_mul ((deriv_I p hx).sub_const 4)
  have he : deficit p =ᶠ[𝓝[≤] x] fun z => 2*c p z^3*(I p z-4) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.1)]
      with z hz hz'
    exact deficit_eq p ⟨hz', le_trans hz hx.2⟩
  convert hd.congr_of_eventuallyEq_of_mem he (mem_Iic.mpr le_rfl) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  rw [deficit_eq p hx]
  unfold speed dA Coupling.geom
  rw [show (p.s x-1)^2-1 = V p x^2 from (geometry p hx).vac.symm]
  unfold c
  field_simp

variable {p}

theorem Regular.input (r : Regular p) (hx : x ∈ Ioc 0 R) : p.t x ≤ V p x := by
  rcases hx.2.eq_or_lt with he | hi
  · rw [he, r.surface]
  · exact (r.interior x ⟨hx.1, hi⟩).le

theorem Regular.floor (r : Regular p) (hx : x ∈ Ioc 0 R) : 4 ≤ I p x := by
  have he : 0 ≤ deficit p x := by
    by_contra! h
    let e := fun z => deficit p z - deficit p x/2
    have hc : ContinuousOn e (Icc 0 R) := (continuous_deficit p).sub continuousOn_const
    have h₀ : 0 ≤ e 0 := by unfold e; rw [deficit_center]; linarith only [h]
    have hp : 0 < e x := by
      apply Coupling.from_zero hc h₀ _ hx
      intro z hz hn
      have hg := geometry p hz
      have hd : deficit p z < 0 := by unfold e at hn; linarith only [hn, h]
      have hd' := deficit_positive hg (dipole p hz).1 rfl hd (post p hz) (r.input hz)
      exact ⟨_, (deriv_deficit p hz).sub_const (deficit p x/2),
        mul_pos (p.bounds z hz).2.2.2.2.2 hd'⟩
    unfold e at hp
    linarith only [h, hp]
  rw [deficit_eq p hx] at he
  have hc := (geometry p hx).posC
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity))

theorem Regular.I_pos (r : Regular p) (hx : x ∈ Ioc 0 R) : 0 < I p x :=
  (by norm_num : (0:ℝ) < 4).trans_le (r.floor hx)

end Profile
end KerrGaps.Ratio
end
