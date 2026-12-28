import KerrGaps.RigidityBridge
import KerrGaps.RatioRates

/-!
# The matched spin level at a moving point of the exterior tail

The locally matched excess is the unique zero of the affine vacuum
comparison. The coefficient is bounded at the crossing, and on the
tail the bound gains the factor i²V⁶. Both estimates use the same
positive Legendre coefficient.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open Matching (dipoleInertia)
open scoped Topology

def exteriorWeight (a T : ℝ) : ℝ := (vA a + Y a T * hA a) / (H a)^2

def sensitivity (p : Region.Path) (x : ℝ) : ℝ :=
  5 * (p.W x - 4*H (p.A x))^2 * exteriorWeight (p.A x) (p.T x) / 288

def inertia (p : Region.Path) (x : ℝ) : ℝ :=
  dipoleInertia (p.A x) (b p x) (H (p.A x))

def matched (p : Region.Path) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  outerGap p q vA hA 0 x / sensitivity p x

variable {p : Region.Path} {q : ℝ → ℝ} {x r : ℝ}

theorem gap_affine (p : Region.Path) (q : ℝ → ℝ) (x δ : ℝ) :
    outerGap p q vA hA δ x = outerGap p q vA hA 0 x - δ * sensitivity p x := by
  unfold outerGap bare sensitivity exteriorWeight Y
  ring

theorem sensitivity_eq (p : Region.Path) (q : ℝ → ℝ) :
    sensitivity p = fun x => outerGap p q vA hA 0 x - outerGap p q vA hA 1 x := by
  funext x
  rw [gap_affine p q x 1]
  ring

theorem gap_matched (hs : 0 < sensitivity p x) (q : ℝ → ℝ) (δ : ℝ) :
    outerGap p q vA hA δ x = sensitivity p x * (matched p q x - δ) := by
  rw [gap_affine,matched,mul_sub,mul_div_cancel₀ _ hs.ne',mul_comm]

theorem vacuum_geometry {a : ℝ} (ha : 1 < a) : Ratio.Geometry a (V a) (H a) (H a * V a) :=
  ⟨ha,V_pos ha,V_square ha,rfl,rfl⟩

/-- Only the flow up to the point of evaluation is required. -/
structure PointData (p : Region.Path) (x : ℝ) : Prop where
  flow : Region.Flow p x
  cap : p.t x ≤ V (p.A x)
  low : p.A x ≤ 5/3

namespace PointData

variable (f : PointData p x)
include f

theorem geom : Ratio.Geometry (p.A x) (V (p.A x)) (H (p.A x))
    (H (p.A x) * V (p.A x)) := vacuum_geometry (f.flow.low x le_rfl)

theorem weight :
    0 < exteriorWeight (p.A x) (p.T x) ∧ exteriorWeight (p.A x) (p.T x) ≤ 600 := by
  have g := f.geom
  have hv := g.pos
  have hh := g.posH
  have hu := g.outer f.low
  have hq : V (p.A x)/p.A x ≤ 33/35 := by
    apply (div_le_iff₀ g.posA).mpr
    linarith only [hu.2.2,g.low]
  obtain ⟨⟨hv₀,hv₁⟩,hh₀,hh₁⟩ := Legendre.basic (div_pos hv g.posA) hq
  rw [← Legendre.vA_eq g.low] at hv₀ hv₁
  rw [← Legendre.hA_eq g.low] at hh₀ hh₁
  have ht := f.flow.post x le_rfl
  have hT := f.flow.T_pos x le_rfl
  have hy : 0 < Y (p.A x) (p.T x) := div_pos hT (by positivity)
  have hb : Y (p.A x) (p.T x) ≤ 15 := by
    have hu' : p.T x / p.t x ^ 2 < 10 := f.flow.Y_bound.2
    have h₁ := (div_lt_iff₀ (pow_pos ht 2)).mp hu'
    have h₂ := pow_le_pow_left₀ ht.le f.cap 2
    unfold Y
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu.1 (sq_nonneg (V (p.A x)))]
  unfold exteriorWeight
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h₃ := mul_le_mul hb hh₁.le hh₀.le (by norm_num)
  linarith only [hv₁,h₃,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hu.1 2]

theorem excessW : 0 < p.W x - 4 * H (p.A x) ∧ p.W x - 4 * H (p.A x) ≤ 6 := by
  have ha := f.low
  have hv := f.geom.posH
  have hd := f.flow.dragging
  have hw := f.flow.W_basic
  have ht := f.cap
  unfold H at *
  constructor <;> linarith only [ha,hv,hd,hw,ht]

theorem coefficient : 0 < sensitivity p x ∧ sensitivity p x ≤ 400 := by
  obtain ⟨hl,hu⟩ := f.excessW
  obtain ⟨hv,hw⟩ := f.weight
  unfold sensitivity
  have hi := mul_le_mul (pow_le_pow_left₀ hl.le hu 2) hw hv.le (by norm_num)
  exact ⟨by positivity,by linarith only [hi]⟩

theorem dipole :
    0 < inertia p x ∧ p.W x - 4 * H (p.A x) ≤ 12 * inertia p x * V (p.A x)^3 := by
  have g := f.geom
  have hp := g.posH
  have hv := g.pos
  have hf := f.excessW.1
  have hw : 0 < p.W x - H (p.A x) := by linarith only [hp,hf]
  have hw' : p.W x - H (p.A x) ≤ 6 := by linarith only [hp,f.flow.W_basic,f.low]
  have he : inertia p x = (p.W x - 4 * H (p.A x)) /
      (2 * (H (p.A x) * V (p.A x))^3 * (p.W x - H (p.A x))) := by
    unfold inertia dipoleInertia b
    rw [sub_add_cancel,← g.idC]
  have hd : 0 < 2 * (H (p.A x) * V (p.A x))^3 * (p.W x - H (p.A x)) := by positivity
  have hi : 0 < inertia p x := he.symm ▸ div_pos hf hd
  have heq := (eq_div_iff hd.ne').mp he
  have h₁ := mul_le_mul (pow_le_one₀ hp.le g.ltH.le (n := 3)) hw' hw.le zero_le_one
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 2 * inertia p x * V (p.A x)^3 by positivity)
  exact ⟨hi,by linarith only [heq,h₂]⟩

/-- This gain of V⁶ in the multiplier is the crucial exponent in VI F. -/
theorem weighted_coefficient :
    sensitivity p x ≤ 1500 * (inertia p x)^2 * (V (p.A x))^6 := by
  have hw := pow_le_pow_left₀ f.excessW.1.le f.dipole.2 2
  have h := mul_le_mul hw f.weight.2 f.weight.1.le (sq_nonneg _)
  unfold sensitivity
  linarith only [h]

theorem deficit_rate :
    V (p.A x) - p.t x ≤ 3 * inertia p x * V (p.A x)^3 := by
  have hh := f.dipole.2
  unfold H at hh
  linarith only [hh,f.flow.dragging]

theorem ceiling : inertia p x * V (p.A x)^2 ≤ 9 := by
  have fx := f.flow
  have hb : 0 < b p x := sub_pos.mpr fx.b_pos
  have hu : b p x < 2 := by
    unfold b
    linarith only [fx.W_basic,fx.low x le_rfl]
  have h := Ratio.inertia_cap f.geom f.low hb hu
  exact weak_inertia f.dipole.1.le (f.geom.outer f.low).1
    (h.le.trans (by norm_num))

end PointData

/-- The multiplier assumption of SpinSequence now follows at the
actual normalized crossing from the projected data alone. -/
theorem History.crossing_coefficient {c : Reference} (f : History c p q)
    (ha : p.A 0 ≤ 5/3) {m : ℝ} (hm : 0 < m) :
    ∃ k ∈ Icc 0 (factor m * 400),
      error m c p q 0 = k * (matched p q 0 - level c) := by
  have h : PointData p 0 := ⟨f.flow,f.vacuum _ le_rfl,ha⟩
  obtain ⟨hl,hu⟩ := h.coefficient
  refine ⟨factor m * sensitivity p 0,
    ⟨(mul_pos (factor_pos hm) hl).le,mul_le_mul_of_nonneg_left hu (factor_pos hm).le⟩,?_⟩
  rw [error_zero,raw_left ha,left,gap_matched hl,mul_assoc]


/-- The locally matched level obeys the differential quotient used in
the paper. No regularity of the matched level is assumed. -/
theorem matched_derivative (f : Region.Flow p r) (hq : Projected p q r)
    (hx : x < r) (ht : p.t x ≤ V (p.A x)) (hs : 0 < sensitivity p x) :
    HasDerivWithinAt (matched p q)
      (fixedSource .bare p vA hA (matched p q x) x / sensitivity p x) (Ici x) x := by
  let δ := matched p q x
  have hd := bare_derivative f hq hx ht (Legendre.laws (f.low x hx.le))
  have hs' := (hd 0).fun_sub (hd 1)
  rw [← sensitivity_eq p q] at hs'
  have hu := (((hd δ).fun_div hs' hs.ne').add_const δ)
  have he : outerGap p q vA hA δ x = 0 := by
    rw [gap_matched hs]
    simp [δ]
  have hid (z : ℝ) (hz : 0 < sensitivity p z) :
      matched p q z = outerGap p q vA hA δ z / sensitivity p z + δ := by
    rw [gap_matched hz,mul_div_cancel_left₀ _ hz.ne',sub_add_cancel]
  have hg := hu.congr_of_eventuallyEq (f₁ := matched p q)
    ((hs'.continuousWithinAt.eventually (lt_mem_nhds hs)).mono hid) (hid x hs)
  rw [he,mul_zero,zero_add,zero_mul,sub_zero] at hg
  apply hg.congr_deriv
  change _ = fixedSource .bare p vA hA δ x / sensitivity p x
  field_simp

/-- The lower differential estimate for the matched excess, with a
constant uniform over all stars and all admissible fixed levels. -/
theorem spin_rate {m : ℝ} (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    (f : Region.Flow p r) (hq : Projected p q r) (hx : x < r)
    (ha : p.A x ≤ 5/3) (ht : p.t x ≤ V (p.A x))
    (hδ : 0 ≤ matched p q x ∧ matched p q x ≤ 21243/1000000) :
    ∃ d, HasDerivWithinAt (matched p q) d (Ici x) x ∧ 0 ≤ d ∧
      V (p.A x) - p.t x ≤ (1296000/m) * (inertia p x)^2 * V (p.A x)^6 * d := by
  have h : PointData p x := ⟨restrict f hx.le,ht,ha⟩
  have hs := h.coefficient.1
  have hl := outer_margin hm hc f hx ha ht hδ
  let d := fixedSource .bare p vA hA (matched p q x) x / sensitivity p x
  have hd : 0 ≤ d := div_nonneg
    ((mul_nonneg (by positivity) (sub_nonneg.mpr ht)).trans hl) hs.le
  refine ⟨d,matched_derivative f hq hx ht hs,hd,?_⟩
  have he : sensitivity p x * d = fixedSource .bare p vA hA (matched p q x) x :=
    mul_div_cancel₀ _ hs.ne'
  have h₁ := mul_le_mul_of_nonneg_right h.weighted_coefficient hd
  rw [he] at h₁
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).mpr
  linarith only [hl,h₁]

end KerrGaps.Rigidity.Bridge
