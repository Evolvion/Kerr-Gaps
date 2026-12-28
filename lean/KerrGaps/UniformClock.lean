import KerrGaps.HartleDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Comparing regular uniform spheres at a common local redshift

The parameter j = 1 + 2h follows the singular uniform equation exactly
even on a regular uniform sphere. Its difference w from A is positive
and satisfies A w' = w(w−2). Near the Buchdahl limit the surface w
vanishes. No comparison of the two infinite center clocks is needed.
-/

noncomputable section
namespace KerrGaps.Hartle.Star

open Set Filter Sharp
open scoped Topology

def j (s : Star) (x : ℝ) := 1+2*(s.path.A x-s.path.t x)
def w (s : Star) (x : ℝ) := s.j x-s.path.A x
def weight (s : Star) (x : ℝ) := (s.w x/2)^((1:ℝ)/20)

namespace Homogeneous

variable {s : Star} (h : s.Homogeneous) {x : ℝ}
include h

theorem ell (hx : x < s.stop) :
    s.path.ℓ x = 2*s.path.A x - 3*s.path.t x := by
  have hp := (h.phase x hx).active
  change s.f.d.h (s.u x) * s.f.qp (s.E (s.u x)) (s.u x) -
    s.path.A x = _
  rw [Projection.Fields.qp,h.matter x hx,show 3*s.f.d.z (s.u x)+3*s.f.d.P (s.u x) =
    3*s.f.sp (s.u x) by unfold Projection.Fields.sp; ring, mul_div_cancel_right₀ _ hp.ne']
  change s.f.d.h (s.u x)*3-(s.f.d.h (s.u x)+s.path.t x) =
    2*(s.f.d.h (s.u x)+s.path.t x)-3*s.path.t x
  ring

theorem dj (hx : x < s.stop) :
    HasDerivWithinAt s.j (Spin.coreFlow (s.j x)/s.path.A x) (Ici x) x := by
  apply (((h.dA hx).fun_sub (h.dt hx)).const_mul 2).const_add 1 |>.congr_deriv
  rw [h.ell hx,Region.rateA,j,Spin.coreFlow]
  ring

theorem cont_j : ContinuousOn s.j (Iic s.stop) :=
  ((h.A_cont.sub h.t_cont).const_mul 2).const_add 1

theorem past_j : Tendsto s.j atBot (𝓝 3) := by
  unfold j
  simpa only [show (1:ℝ)+2*(1-0)=3 by norm_num] using
    (((h.center_A.sub h.center_t).const_mul 2).const_add 1)

theorem j_lt (hx : x ≤ s.stop) : s.j x < 3 := by
  have hp := h.hpos hx
  have hu : s.f.d.h (s.u x) < 1 := by
    nlinarith only [hp,h.hsquare hx,(h.compact _ hx).1]
  rw [j,show s.path.A x-s.path.t x = s.f.d.h (s.u x) by exact add_sub_cancel_right _ _]
  linarith

theorem j_range (hx : x ≤ s.stop) : s.j x ∈ Tube.domain := by
  have hm : MonotoneOn (-s.j) (Icc x s.stop) := by
    refine Rigidity.ordered (h.cont_j.neg.mono Icc_subset_Iic_self) ?_
    intro z hz
    refine ⟨_,(h.dj hz.2).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_
      (h.flow.posA _ hz.2.le).le)⟩
    have hh : 0 < s.path.A z-s.path.t z := by
      rw [show s.path.A z-s.path.t z = s.f.d.h (s.u z) by exact add_sub_cancel_right _ _]
      exact h.hpos hz.2.le
    have hl : 1 < s.j z := by rw [j]; linarith
    unfold Spin.coreFlow
    nlinarith only [hl,h.j_lt hz.2.le]
  have hg := Rigidity.Bridge.vacuum_geometry (h.low (x := s.stop) le_rfl)
  have he := (hg.outer (h.boundary_A h.ordered)).1
  rw [Sharp.H,← h.endpt] at he
  refine ⟨le_trans ?_ (neg_le_neg_iff.mp
    (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)),h.j_lt hx⟩
  rw [j]
  linarith only [he]

theorem w_range (hx : x ≤ s.stop) : s.w x ∈ Ioc (0:ℝ) 2 := by
  have hm := RatioBridge.strict_cap h.flow (h.mean h.ordered) x hx
  unfold Sharp.s at hm
  rw [w,j]
  constructor <;> linarith only [hm,h.input hx,h.low hx]

theorem dw (hx : x < s.stop) :
    HasDerivWithinAt s.w (s.w x*(s.w x-2)/s.path.A x) (Ici x) x := by
  apply ((h.dj hx).fun_sub (h.dA hx)).congr_deriv
  unfold w j Region.rateA Spin.coreFlow
  ring

theorem weight_pos (hx : x ≤ s.stop) : 0 < s.weight x :=
  Real.rpow_pos_of_pos (half_pos (h.w_range hx).1) _

theorem weight_lower (hx : x ≤ s.stop) : s.w x ≤ 2*s.weight x := by
  have hw := h.w_range hx
  have hm := Real.rpow_le_rpow_of_exponent_ge (half_pos hw.1)
    (by linarith only [hw.2] : s.w x/2 ≤ 1) (by norm_num : (1:ℝ)/20 ≤ 1)
  rw [Real.rpow_one] at hm
  unfold weight
  linarith

theorem weight_cont : ContinuousOn s.weight (Iic s.stop) :=
  ((h.cont_j.sub h.A_cont).div_const 2).rpow_const (p := (1:ℝ)/20) (fun _ _ => Or.inr (by norm_num))

theorem weight_deriv (hx : x < s.stop) :
    HasDerivWithinAt s.weight
      ((s.w x-2)*s.weight x/20/s.path.A x) (Ici x) x := by
  have hw := (h.w_range hx.le).1
  apply (((h.dw hx).div_const 2).rpow_const (p := (1:ℝ)/20)
    (Or.inl (half_pos hw).ne')).congr_deriv
  rw [Real.rpow_sub_one (half_pos hw).ne',weight]
  have ha := h.flow.posA _ hx.le
  field_simp

theorem weight_center : Tendsto s.weight atBot (𝓝 1) := by
  have hp := (Real.continuous_rpow_const
    (by norm_num : (0:ℝ) ≤ 1/20)).continuousAt.tendsto.comp
      ((h.past_j.sub h.center_A).div_const 2)
  rw [show ((3:ℝ)-1)/2=1 by norm_num] at hp
  unfold weight w
  simpa only [Real.one_rpow,Function.comp_def,Pi.sub_apply] using hp

end Homogeneous
end KerrGaps.Hartle.Star
