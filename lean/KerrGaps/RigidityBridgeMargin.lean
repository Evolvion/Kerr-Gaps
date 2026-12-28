import KerrGaps.SpinSources
import KerrGaps.RigiditySpin
import Mathlib.Tactic.FunProp

/-!
# A uniform quantitative margin from the sharp outer certificate

The sign calculation evaluates two affine endpoints. We take their
minimum on a *closed* parameter box. The sharper W bound supplies a
strict margin at the upper face of X for β>0. At β=0 the polynomials
reduce to elementary positive expressions even at X=4. This treatment
includes the limiting vacuum face and does not divide by β at zero.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior Source
open Source.Poly (outer)
open Legendre (vA hA)
open scoped Topology

/-- Coordinates β, ρ, X, δVₑ, δHₑ. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ

def domain : Set Point :=
  (Icc (0,0,0,0,0) (1/2,1,4,509832/4000000,318645/4000000) ∩
    {z | z.1 ≤ z.2.1}) ∩
    {z | z.2.2.1 ≤ 4 - (4-5931/5000)*z.1}

def pair (z : Point) : ℝ :=
  min (fixed .bare .zero z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fixed .bare .weighted z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

theorem compact_domain : IsCompact domain := by
  refine (isCompact_Icc.inter_right (isClosed_le continuous_fst
    (continuous_fst.comp continuous_snd))).inter_right ?_
  exact isClosed_le (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_const.sub (continuous_const.mul continuous_fst))

theorem domain_nonempty : domain.Nonempty := by
  refine ⟨(0,0,0,0,0),⟨⟨le_rfl,?_⟩,show (0:ℝ) ≤ 0 from le_rfl⟩,?_⟩
  · exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · change (0 : ℝ) ≤ 4-(4-5931/5000)*0
    norm_num

theorem pair_pos {z : Point} (hz : z ∈ domain) : 0 < pair z := by
  obtain ⟨β,ρ,X,L,H⟩ := z
  obtain ⟨⟨⟨hl,hu⟩,hr⟩,hx⟩ := hz
  change 0 ≤ β ∧ 0 ≤ ρ ∧ 0 ≤ X ∧ 0 ≤ L ∧ 0 ≤ H at hl
  change β ≤ 1/2 ∧ ρ ≤ 1 ∧ X ≤ 4 ∧ L ≤ 509832/4000000 ∧ H ≤ 318645/4000000 at hu
  change β ≤ ρ at hr
  change X ≤ 4 - (4-5931/5000)*β at hx
  rcases hl.1.eq_or_lt with h | h
  · subst β
    norm_num [pair,fixed,endpoint,compact,P₀,P₁,N,pref,row]
    constructor <;> positivity
  have hh : Source.Chart outer β ρ X := by
    refine ⟨by norm_num [outer],by norm_num [outer],by norm_num [outer],h.le,
      ?_,⟨hr,hu.2.1⟩,hl.2.2.1,?_⟩ <;> norm_num [outer]
    · linarith only [hu.1]
    · linarith only [hx,h]
  have ml : 0 < (outer.maxL : ℝ) := by norm_num [outer]
  have mh : 0 < (outer.maxH : ℝ) := by norm_num [outer]
  have boundsL : 0 ≤ L ∧ L ≤ (outer.maxL : ℝ) / outer.denom := by
    norm_num [outer]
    exact ⟨hl.2.2.2.1,by linarith only [hu.2.2.2.1]⟩
  have boundsH : 0 ≤ H ∧ H ≤ (outer.maxH : ℝ) / outer.denom := by
    norm_num [outer]
    exact ⟨hl.2.2.2.2,by linarith only [hu.2.2.2.2]⟩
  exact lt_min (hh.uniform Poly.outer_zero ml mh boundsL boundsH)
    (hh.uniform Poly.outer_weighted ml mh boundsL boundsH)

private theorem c_compact : ContinuousOn (fun z : Point => compact z.1) domain := by
  unfold compact
  refine (continuousOn_const.mul continuous_fst.continuousOn).div
    ((continuousOn_const.add continuous_fst.continuousOn).pow 2) ?_
  intro z hz
  have h : 0 ≤ z.1 := (show 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧
    0 ≤ z.2.2.2.1 ∧ 0 ≤ z.2.2.2.2 from hz.1.1.1).1
  change (1 + z.1)^2 ≠ 0
  positivity

theorem pair_cont : ContinuousOn pair domain := by
  have h := c_compact
  have hn (w : Source.Row) : ContinuousOn (fun z : Point => N w (compact z.1) z.2.2.1) domain := by
    simp only [N]
    fun_prop
  have hp : ContinuousOn (fun z : Point =>
      P₀ .bare (compact z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) domain := by
    simp only [P₀,pref,e₀,E]
    fun_prop
  have hq : ContinuousOn (fun z : Point =>
      P₁ .bare (compact z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) domain := by
    simp only [P₁,pref,e₁,E]
    fun_prop
  unfold pair fixed
  simp only [endpoint]
  fun_prop

theorem margin : ∃ m > 0, ∀ z ∈ domain, m ≤ pair z := by
  obtain ⟨z,hz,hm⟩ := compact_domain.exists_isMinOn domain_nonempty pair_cont
  exact ⟨pair z,pair_pos hz,fun _ h => hm h⟩


/-- The factor d of the lower endpoint in the weighted interpolation
is at most one. A common lower bound for the two endpoints therefore
also bounds the actual, unscaled combination from below. -/
theorem affine_margin {p q θ d w m : ℝ} (hd : 0 < d) (hu : d ≤ 1) (ht : 0 ≤ θ)
    (hw : d * θ ≤ w) (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ d*p+w*q) :
    m ≤ p + θ*q := by
  rcases le_total 0 q with h | h
  · exact hp.trans (le_add_of_nonneg_right (mul_nonneg ht h))
  · apply le_of_mul_le_mul_left _ hd
    linarith only [hq,mul_le_mul_of_nonneg_right hu hm.le,
      mul_le_mul_of_nonpos_right hw h]

/-- A common positive margin including arbitrarily small β, uniformly
in the level δ and the exterior functions in the certified rectangle. -/
theorem box_margin {m β ρ X θ δ v h : ℝ} (hm : 0 < m)
    (hc : ∀ z ∈ domain, m ≤ pair z)
    (b : Region.Box β ρ X θ) (hb : β ≤ 1/2)
    (d : 0 ≤ δ ∧ δ ≤ 21243/1000000)
    (hv : 0 ≤ v ∧ v ≤ 6) (hh : 0 ≤ h ∧ h ≤ 15/4) :
    m ≤ combined .bare (compact β) ρ X θ (δ*v) (δ*h) := by
  have hp := b.beta_pos
  have hr := hp.trans_le b.input.1
  have hz : (β,ρ,X,δ*v,δ*h) ∈ domain := by
    refine ⟨⟨⟨⟨hp.le,hr.le,b.slope_nonneg,mul_nonneg d.1 hv.1,
      mul_nonneg d.1 hh.1⟩,⟨hb,b.input.2,?_,?_,?_⟩⟩,b.input.1⟩,b.slope_sharp.le⟩
    · linarith only [b.slope_basic,hp]
    · exact (mul_le_mul d.2 hv.2 hv.1 (by norm_num)).trans (by norm_num)
    · exact (mul_le_mul d.2 hh.2 hh.1 (by norm_num)).trans (by norm_num)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hc _ hz)
  have hw : 2*β^2*ρ^2 ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le b.input.2)).trans b.beta_sq.le
  exact affine_margin (by positivity) hw b.theta_pos.le b.weighted.le hm h₁ h₂

/-- On the certified outer sector, the source contains a uniform
linear factor in V−t. The remaining geometric denominator is ≤ 3. -/
theorem outer_margin {m δ x r : ℝ} {p : Region.Path}
    (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    (f : Region.Flow p r) (hx : x < r) (ha : p.A x ≤ 5/3)
    (ht : p.t x ≤ V (p.A x)) (d : 0 ≤ δ ∧ δ ≤ 21243/1000000) :
    (m / 864) * (V (p.A x) - p.t x) ≤ fixedSource .bare p vA hA δ x := by
  have hl := f.low x hx.le
  have hV := V_pos hl
  have g := (restrict f hx.le).geometry hV (V_square hl) ht
  have b := (restrict f hx.le).box hV (V_square hl) ht
  have hb : Region.beta (p.A x) (V (p.A x)) ≤ 1/2 := by
    by_contra! h
    have hh := mul_pos
      (show 0 < (Region.beta (p.A x) (V (p.A x)))^2-(1/2)^2 by nlinarith only [h])
      (show 0 < p.A x+1 by linarith only [hl])
    linarith only [hh,g.beta_square,ha]
  obtain ⟨hv,hh⟩ := Legendre.joint_chart g
  have hpos := box_margin hm hc b hb d hv hh
  have hH := H_pos hl
  have hu : H (p.A x) ≤ 1 := by
    unfold H
    linarith only [g.input,g.cap]
  have hA := f.posA x hx.le
  have hd : (H (p.A x))^4 * p.A x ≤ 3 :=
    (mul_le_of_le_one_left hA.le (pow_le_one₀ hH.le hu)).trans (f.high x hx.le).le
  have hden := mul_pos (pow_pos hH 4) hA
  have hdiff := sub_nonneg.mpr ht
  have hmul := div_le_div_of_nonneg_left
    (show 0 ≤ (V (p.A x)-p.t x)*(1/288) by positivity) hden hd
  have hnum := mul_nonneg hdiff (show (0:ℝ) ≤ 1/288 by norm_num)
  refine le_trans ?_ (mul_le_mul hmul hpos hm.le (div_nonneg hnum hden.le))
  exact le_of_eq (by ring)

end KerrGaps.Rigidity.Bridge
