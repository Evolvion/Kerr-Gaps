import KerrGaps.RigidityBridgeReadout
import KerrGaps.RatioFlow

/-!
# Inertia on a normalized exterior tail

Use the quotient in W and H and the projected evolution of W.
This is the right derivative in τ, while the ratio comparison uses
one-sided derivatives in the physical radius coordinate.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open scoped Topology

private theorem quotient_rate {A V H c W : ℝ} (g : Ratio.Geometry A V H c)
    (hw : 2*A < W) (da dw : ℝ) :
    let dh := -H/V*da
    let dc := H^2/V*da
    let n := W-4*H
    let d := 2*c^3*(W-H)
    let dn := dw-4*dh
    let dd := 2*(3*c^2*dc)*(W-H) + 2*c^3*(dw-dh)
    (dn*d-n*dd)/d^2 =
      Ratio.partialI H c (W-2*A) *
        ((dw-2*da)+ Ratio.phi A V (W-2*A)/V^2*da) := by
  have hh := g.posH
  have hv := g.pos
  have hp : 0 < W-H := by linarith only [hw,g.low,g.ltH]
  have h₁ : 1+(W-2*A)*H = H*(W-H) := by linarith only [g.idA]
  have h₂ : Ratio.phi A V (W-2*A) = 2*V^2 + W*V - (W-4*H)*(W-H) := by
    unfold Ratio.phi
    rw [g.red]
    linarith only [g.vac]
  dsimp only
  unfold Ratio.partialI
  rw [h₁,h₂,g.comp]
  field_simp
  ring

variable {p : Region.Path} {x r : ℝ}

def quotient (p : Region.Path) (x : ℝ) : ℝ :=
  (p.W x - 4*H (p.A x)) / (2 * C (p.A x)^3 * (p.W x-H (p.A x)))

theorem inertia_quotient (ha : 1 < p.A x) : inertia p x = quotient p x := by
  unfold inertia Matching.dipoleInertia b quotient C
  rw [sub_add_cancel,← (vacuum_geometry ha).idC]

theorem inertia_cont (f : Region.Flow p r) : ContinuousOn (inertia p) (Iic r) := by
  have hh := cont_H f
  have hc : ContinuousOn (fun z => C (p.A z)) (Iic r) := hh.mul (cont_V f)
  have he : ContinuousOn (quotient p) (Iic r) := by
    refine (f.cw.sub (hh.const_mul _)).div (((hc.pow 3).const_mul _).mul
      (f.cw.sub hh)) ?_
    intro z hz
    have g := vacuum_geometry (f.low z hz)
    have hw : 0 < p.W z - H (p.A z) := by
      linarith only [(restrict f hz).b_pos,g.low,g.ltH]
    exact (mul_pos (mul_pos (by norm_num) (pow_pos g.posC 3)) hw).ne'
  exact he.congr (fun z hz => inertia_quotient (f.low z hz))

def iRate (p : Region.Path) (x : ℝ) : ℝ :=
  Ratio.rateI (p.A x) (V (p.A x)) (H (p.A x)) (C (p.A x)) (b p x) (p.t x)

theorem inertia_derivative (f : Region.Flow p r) (hx : x < r) :
    HasDerivWithinAt (inertia p)
      ((V (p.A x)-p.t x) / p.A x * iRate p x) (Ici x) x := by
  have g := vacuum_geometry (f.low x hx.le)
  have hw := (restrict f hx.le).b_pos
  have hp : 0 < p.W x - H (p.A x) := by linarith only [hw,g.low,g.ltH]
  let da := Region.rateA (p.A x) (p.t x)/p.A x
  have dA := f.da x hx
  have dH : HasDerivWithinAt (fun z => H (p.A z))
      (-H (p.A x)/V (p.A x)*da) (Ici x) x := by
    have hv := g.pos
    apply (dA.fun_sub ((V_deriv g.low).comp_hasDerivWithinAt x dA)).congr_deriv
    unfold H da
    field_simp
    ring
  have dC : HasDerivWithinAt (fun z => C (p.A z))
      (H (p.A x)^2/V (p.A x)*da) (Ici x) x := by
    apply ((C_deriv g.low).comp_hasDerivWithinAt x dA).congr_deriv
    have he : K (C (p.A x)) = H (p.A x)^2 := by
      unfold K C
      linarith only [g.unit]
    rw [he]
  have hNum := (f.dw x hx).fun_sub (dH.const_mul 4)
  have hDen := ((dC.fun_pow 3).const_mul 2).fun_mul ((f.dw x hx).fun_sub dH)
  have hQ := hNum.fun_div hDen (mul_pos (mul_pos (by norm_num) (pow_pos g.posC 3)) hp).ne'
  have hres : HasDerivWithinAt (quotient p)
      ((V (p.A x)-p.t x) / p.A x * iRate p x) (Ici x) x := by
    apply hQ.congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,C]
    rw [quotient_rate g hw]
    have hg : Ratio.Geometry (p.A x+1-1) (V (p.A x)) (H (p.A x)) (C (p.A x)) := by
      rw [add_sub_cancel_right]; exact g
    have hr := Ratio.inertia_difference (p.A x+1) (p.t x) (b p x) hg
    rw [add_sub_cancel_right] at hr
    have he : Coupling.geom (p.A x+1) (p.t x) = Region.rateA (p.A x) (p.t x) := by
      unfold Coupling.geom Region.rateA
      ring
    have hb : Coupling.bRate (p.A x+1) (p.t x) (b p x) =
        Region.rateW (p.A x) (p.t x) (p.W x) - 2*Region.rateA (p.A x) (p.t x) := by
      unfold Coupling.bRate b Region.rateW Region.rateA
      ring
    rw [he,hb] at hr
    unfold iRate Ratio.rateI C da
    unfold b at hr ⊢
    linear_combination
      Ratio.partialI (H (p.A x)) (H (p.A x)*V (p.A x)) (p.W x-2*p.A x) / p.A x * hr
  apply hres.congr_of_eventuallyEq _ (inertia_quotient g.low)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with z hz
  exact inertia_quotient (f.low z (le_of_lt hz))

/-- The extra factor V in the absolute estimate controls a possible
negative rate. Using V⁶ on both sides of the comparison avoids any
appeal to a sharp inertia theorem at the surface. -/
theorem absolute_rate {A v h c d t : ℝ} (g : Ratio.Geometry A v h c)
    (hu : A ≤ 5/3) (hv : v ≤ 4/3) (hd : 0 < d) (hd' : d ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ v) :
    |Ratio.rateI A v h c d t| * v^6 ≤ 288 := by
  have hp := g.pos
  have hh := g.posH
  have pd := Ratio.partialI_pos hh g.posC hd
  have hu₁ : Ratio.partialI h c d * v^3 ≤ 3/2 := by
    unfold Ratio.partialI
    rw [g.comp,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (show 1 ≤ 1 + d*h by linarith only [mul_pos hd hh]) 2
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ h^3*v^3 by positivity)]
  have he : |Ratio.phi A v d| ≤ 20 := by
    have hb := g.posA
    unfold Ratio.phi
    rw [abs_le]
    constructor <;> nlinarith only [mul_pos hb hd, mul_pos hp hd, sq_nonneg d,
      mul_le_mul hv hd' hd.le (by norm_num),mul_le_mul hu hd' hd.le (by norm_num),
      pow_le_pow_left₀ hd.le hd' 2]
  let e := 4*d + 2*(v+t)/v^2*Ratio.phi A v d
  have hb : |e| * v ≤ 96 := by
    have h₁ : e * v = 4*d*v + (2*(v+t)/v)*Ratio.phi A v d := by
      unfold e
      field_simp
    have h₂ : 2*(v+t)/v ≤ 4 := (div_le_iff₀ hp).mpr (by linarith only [ht'])
    rw [← abs_of_pos hp,← abs_mul,h₁]
    apply (abs_add_le ..).trans
    rw [abs_mul (2*(v+t)/v),abs_of_pos (show 0 < 2*(v+t)/v by positivity),
      abs_of_pos (show 0 < 4*d*v by positivity)]
    nlinarith only [mul_le_mul hd' hv hp.le (by norm_num),
      mul_le_mul h₂ he (abs_nonneg _) (by norm_num)]
  have hb' : |e| * v^3 ≤ 192 := by
    have hh' : v^2 ≤ 2 := (pow_le_pow_left₀ hp.le hv 2).trans (by norm_num)
    linarith only [mul_le_mul hb hh' (sq_nonneg v) (by norm_num)]
  change |Ratio.partialI h c d * e| * v^6 ≤ _
  rw [abs_mul,abs_of_pos pd]
  linarith only [mul_le_mul hu₁ hb' (by positivity) (by norm_num)]

theorem PointData.inertia_rate (f : PointData p x) (hu : V (p.A x) ≤ 4/3) :
    |(V (p.A x)-p.t x) / p.A x * iRate p x| * V (p.A x)^6 ≤ 288*(V (p.A x)-p.t x) := by
  have g := f.geom
  have hb : 0 < b p x := sub_pos.mpr f.flow.b_pos
  have hb' : b p x ≤ 2 := by
    unfold b
    linarith only [f.flow.W_basic,g.low]
  have h := absolute_rate g f.low hu hb hb' (f.flow.post x le_rfl).le f.cap
  have hl := sub_nonneg.mpr f.cap
  rw [abs_mul,abs_of_nonneg (div_nonneg hl g.posA.le),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg hl g.posA.le)).trans
    (by linarith only [div_le_self hl g.low.le])

end KerrGaps.Rigidity.Bridge
