import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vacuum readout for axial perturbations

At a common exterior radius, G and F are the growing and decaying solutions.
DG and DF denote their derivatives with respect to the logarithm of radius.
The readout q is the coefficient in G − qF, so q = S for a magnetic tide
and q = 2 (Ī − 4) for rotation. All statements use values at that radius.
-/

noncomputable section
namespace KerrGaps.Vacuum

/-- Project the logarithmic derivative of Y to the signed slope variable. -/
def project (σ A h Y DY : ℝ) : ℝ := h * (DY / Y + 2*σ) - (1+σ)*A

/-- Ratio of the exterior coefficients with the sign convention G − qF. -/
def readout (G F bG bF b : ℝ) : ℝ := G/F * ((b-bG)/(b-bF))

/-- Dipole normalization of the coefficient ratio. -/
def inertia (G F bG bF b : ℝ) : ℝ := 4 + readout G F bG bF b / 2

/-- Projected slope of the exterior combination G − qF. -/
def slope (G F bG bF q : ℝ) : ℝ := (G*bG - q*F*bF)/(G - q*F)

variable {σ A h G F DG DF bG bF b B q : ℝ}

/-- The shift in the projection cancels in the Wronskian. -/
theorem project_sub (σ A h : ℝ) (hG : 0 < G) (hF : 0 < F) (DG DF : ℝ) :
    project σ A h G DG - project σ A h F DF =
      h * (DG*F - DF*G) / (G*F) := by
  unfold project
  field_simp
  ring

theorem project_order (σ A : ℝ) (hh : 0 < h) (hG : 0 < G) (hF : 0 < F)
    (hw : 0 < DG*F - DF*G) :
    project σ A h F DF < project σ A h G DG := by
  rw [← sub_pos, project_sub σ A h hG hF]
  positivity

/-- These two slope signs follow from the basis signs for either fluid state. -/
theorem basis_signs (hσ : σ^2 = 1) (hh : 0 < h) (ha : h ≤ A)
    (hG : 0 < G) (hF : 0 < F) (hdG : 0 < DG) (hdF : DF < 0) :
    project σ A h F DF < 0 ∧ project σ A h F DF < project σ A h G DG := by
  refine ⟨?_, project_order σ A hh hG hF (sub_pos.mpr
    ((mul_neg_of_neg_of_pos hdF hG).trans (mul_pos hdG hF)))⟩
  have hlo : 0 ≤ 1 + σ := by nlinarith [sq_nonneg (σ+1)]
  have hhi : 0 ≤ 1 - σ := by nlinarith [sq_nonneg (σ-1)]
  unfold project
  linarith only [mul_neg_of_pos_of_neg hh (div_neg_of_neg_of_pos hdF hF),
    mul_nonneg hlo (sub_nonneg.mpr ha), mul_nonneg hhi hh.le]

/-- The exact difference formula exposes a strictly positive multiplier. -/
theorem readout_sub (G F bG : ℝ) (h₁ : bF < B) (h₂ : bF < b) :
    readout G F bG bF b - readout G F bG bF B =
      (G/F * ((bG-bF)/((b-bF)*(B-bF)))) * (b-B) := by
  have hb := (sub_pos.mpr h₂).ne'
  have hB := (sub_pos.mpr h₁).ne'
  unfold readout
  rw [← mul_sub, mul_assoc]
  congr 1
  field_simp
  ring

/-- Strict ordering holds for either σ. The negative sign reverses both orders. -/
theorem signed_readout_lt_iff (hG : 0 < G) (hF : 0 < F) (hf : bF < 0) (hw : bF < bG)
    (hB : 0 < B) (hb : 0 < b) :
    σ * readout G F bG bF B < σ * readout G F bG bF b ↔ σ*B < σ*b := by
  have h₁ := hf.trans hB
  have h₂ := hf.trans hb
  have hm := mul_pos (div_pos hG hF) (div_pos (sub_pos.mpr hw)
    (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)))
  rw [← sub_pos, ← mul_sub, readout_sub G F bG h₁ h₂, mul_left_comm,
    mul_pos_iff_of_pos_left hm, mul_sub, sub_pos]

theorem signed_readout_lt (hG : 0 < G) (hF : 0 < F) (hf : bF < 0) (hw : bF < bG)
    (hB : 0 < B) (hb : 0 < b) (hgap : 0 < σ*(b-B)) :
    σ * readout G F bG bF B < σ * readout G F bG bF b :=
  (signed_readout_lt_iff hG hF hf hw hB hb).mpr (sub_pos.mp (by rwa [← mul_sub]))

theorem inertia_lt (hG : 0 < G) (hF : 0 < F) (hf : bF < 0) (hw : bF < bG)
    (hB : 0 < B) (hb : 0 < b) (hgap : B < b) :
    inertia G F bG bF B < inertia G F bG bF b := by
  have hq := (signed_readout_lt_iff (σ := 1) hG hF hf hw hB hb).mpr (by simpa)
  unfold inertia
  linarith only [hq]

/-- Taking the projected logarithmic derivative of G − qF gives the inverse map. -/
theorem project_sub_mul (σ A h : ℝ) (hG : 0 < G) (hF : 0 < F)
    (hn : G - q*F ≠ 0) (DG DF : ℝ) :
    project σ A h (G-q*F) (DG-q*DF) =
      slope G F (project σ A h G DG) (project σ A h F DF) q := by
  unfold project slope
  field_simp
  ring

/-- A nonzero exterior solution with positive slope has a nonzero growing
amplitude. Its readout recovers minus the decaying to growing amplitude ratio. -/
theorem readout_combination {a d : ℝ} (hG : 0 < G) (hF : 0 < F)
    (hne : a*G+d*F ≠ 0) (hf : project σ A h F DF < 0)
    (hb : 0 < project σ A h (a*G+d*F) (a*DG+d*DF)) :
    a ≠ 0 ∧ readout G F (project σ A h G DG) (project σ A h F DF)
      (project σ A h (a*G+d*F) (a*DG+d*DF)) = -d/a := by
  let w := project σ A h (a*G+d*F) (a*DG+d*DF)
  let g := project σ A h G DG
  let f := project σ A h F DF
  have hd : w - f ≠ 0 := (sub_pos.mpr (hf.trans hb)).ne'
  have hm : w * (a*G+d*F) = a*G*g+d*F*f := by
    unfold w g f project
    field_simp
    ring
  have ha : a ≠ 0 := by
    intro he
    apply (mul_ne_zero hd hne)
    rw [he] at hm ⊢
    linear_combination hm
  refine ⟨ha, ?_⟩
  change G/F * ((w-g)/(w-f)) = -d/a
  field_simp
  linear_combination hm

/-- In particular, the ratio read from a normalized exterior equals q. -/
theorem readout_slope (hG : 0 < G) (hF : 0 < F) (hw : bF < bG) (hn : G-q*F ≠ 0) :
    readout G F bG bF (slope G F bG bF q) = q := by
  have hd : slope G F bG bF q - bF = G * (bG-bF) / (G-q*F) := by
    unfold slope
    field_simp
    ring
  have hu : slope G F bG bF q - bG = q * F * (bG-bF) / (G-q*F) := by
    unfold slope
    field_simp
    ring
  have hw' := (sub_pos.mpr hw).ne'
  unfold readout
  rw [hd, hu]
  have hn' : G - F*q ≠ 0 := by rwa [mul_comm F]
  field_simp

/-- Derivative of the coefficient readout with respect to the projected slope. -/
theorem readout_hasDerivAt (G F bG : ℝ) (hl : bF < b) :
    HasDerivAt (readout G F bG bF) (G/F * ((bG-bF)/(b-bF)^2)) b := by
  have hi := hasDerivAt_id' b
  have hd := (hi.sub_const bG).fun_div (hi.sub_const bF) (sub_pos.mpr hl).ne'
  unfold readout
  convert hd.const_mul (G/F) using 1
  ring

theorem readout_deriv_pos (hG : 0 < G) (hF : 0 < F) (hw : bF < bG) (hl : bF < b) :
    0 < deriv (readout G F bG bF) b := by
  rw [(readout_hasDerivAt G F bG hl).deriv]
  exact mul_pos (div_pos hG hF) (div_pos (sub_pos.mpr hw) (pow_pos (sub_pos.mpr hl) 2))

/-- Derivative of the exterior slope with respect to q. -/
theorem slope_hasDerivAt (bG bF : ℝ) (hn : G-q*F ≠ 0) :
    HasDerivAt (slope G F bG bF) (G*F*(bG-bF)/(G-q*F)^2) q := by
  have hl := (hasDerivAt_id' q).mul_const F
  have hd := ((hl.mul_const bF).const_sub (G*bG)).fun_div (hl.const_sub G) hn
  unfold slope
  convert hd using 1
  ring

/-- For tides set m = 1, d = 0. For the dipole set σ = 1, m = 2, d = −8.
This is the positive derivative of the signed slope with respect to the response. -/
theorem signed_slope_hasDerivAt {m d γ : ℝ} (bG bF : ℝ) (hσ : σ^2 = 1)
    (hn : G-σ*(m*γ+d)*F ≠ 0) :
    HasDerivAt (fun z => σ * slope G F bG bF (σ*(m*z+d)))
      (m*G*F*(bG-bF)/(G-σ*(m*γ+d)*F)^2) γ := by
  have hq := (((hasDerivAt_id' γ).const_mul m).add_const d).const_mul σ
  have hs := ((slope_hasDerivAt bG bF hn).comp γ hq).const_mul σ
  convert hs using 1
  · rfl
  · linear_combination -(m*G*F*(bG-bF)/(G-σ*(m*γ+d)*F)^2) * hσ

theorem signed_slope_deriv_pos {m d γ : ℝ} (hσ : σ^2 = 1) (hm : 0 < m)
    (hG : 0 < G) (hF : 0 < F) (hw : bF < bG) (hn : G-σ*(m*γ+d)*F ≠ 0) :
    0 < deriv (fun z => σ * slope G F bG bF (σ*(m*z+d))) γ := by
  rw [(signed_slope_hasDerivAt bG bF hσ hn).deriv]
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hw)) (sq_pos_of_ne_zero hn)

/-- With the dipole basis G = x² − 8/x and F = 1/x, the coefficient readout
agrees with the inertia in the projected slope variables at C = 1/x. -/
theorem inertia_dipole {x : ℝ} (hx : 2 < x) (hh : 0 < h) (ha : h ≤ A)
    (hb : 0 < b) :
    inertia (x^2-8/x) (1/x)
      (project 1 A h (x^2-8/x) (2*x^2+8/x))
      (project 1 A h (1/x) (-(1/x))) b =
        (b+2*A-4*h) / (2*(1/x)^3*(b+2*A-h)) := by
  have hx' : 0 < x := by linarith
  have hg : 0 < x^3-8 := by
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < x^2+2*x+4 by positivity)]
  have hd : 0 < b+2*A-h := by linarith
  have hf : project 1 A h (1/x) (-(1/x)) = h-2*A := by
    unfold project
    field_simp
    ring
  unfold inertia readout
  rw [hf, show b-(h-2*A) = b+2*A-h by ring]
  unfold project
  field_simp
  ring

end KerrGaps.Vacuum
