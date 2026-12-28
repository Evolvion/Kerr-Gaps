import KerrGaps.HartleFlow
import KerrGaps.UniformDigits

/-!
# Reading the inequalities at the physical surface

The surface is now specified by the original compactness, lapse,
dragging slope and Hartle combinations. The only exterior functions
are the fixed Schwarzschild basis. Equality with the comparison
readout is proved, so no additional surface identity is a premise.
-/

noncomputable section
namespace KerrGaps.Hartle.Star

open Set Filter Sharp Sharp.Exterior
open scoped Topology

/-- Direct Hartle surface data in the conventions of the paper. -/
def surface (s : Star) : Matching.Surface :=
  let x := s.u s.stop
  ⟨s.f.d.z x, s.f.d.h x, s.f.η x, s.f.t₂ x, s.f.B₂ x,
    Legendre.vA (s.f.d.A x), Legendre.hA (s.f.d.A x)⟩

namespace Regular

variable {s : Star} (h : s.Regular)
include h

theorem surface_h : H (s.path.A s.stop) = s.f.d.h (s.u s.stop) := by
  rw [H,← h.endpt]
  exact add_sub_cancel_right _ _

theorem compactness : C (s.path.A s.stop) = s.f.d.z (s.u s.stop) := by
  rw [C,h.surface_h,← h.endpt,h.product le_rfl,Projection.Fields.sp,h.surface,add_zero]

theorem surface_eq : s.obs = s.surface := by
  let x := s.u s.stop
  have hh : 0 < s.f.d.h x := h.hpos le_rfl
  have ht : 0 < s.f.d.t x := h.tpos le_rfl
  have hc : H (s.path.A s.stop)*V (s.path.A s.stop) = s.f.d.z x := h.compactness
  dsimp only [obs,Stellar.surface]
  rw [hc,h.surface_h,← h.endpt]
  change Matching.Surface.mk (s.f.d.z x) (s.f.d.h x) (s.f.W x/s.f.d.h x-4)
    (s.f.T x/(2*s.f.d.h x*s.f.d.t x^2))
    ((s.f.Qp x-Projection.F (s.f.d.A x) (s.f.d.t x) (s.f.T x))/s.f.d.h x^2) _ _ = _
  rw [Projection.Fields.W,mul_div_cancel_left₀ _ hh.ne', add_sub_cancel_left,
    Projection.Fields.Qp,add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_pos hh 2).ne',
    Projection.Fields.T,mul_div_cancel_left₀ _ (show 2*s.f.d.h x*s.f.d.t x^2 ≠ 0 by positivity)]
  rfl

theorem admissible : Matching.Admissible s.surface := by
  rw [← h.surface_eq]
  exact (Stellar.trace h.flow s.spin h.endpt).adm

/-- No assumption of density ordering or dominant energy. -/
theorem fluid :
    4 < s.surface.Ibar ∧ 10063/10000 < s.surface.Qbar ∧
    1 + s.surface.Lambda/s.surface.Ibar^2 + 9/2000 < s.surface.Qbar := by
  rw [← h.surface_eq]
  exact Stellar.fluid h.motion h.endpt

/-- Both gaps are compared with the same explicitly constructed star. -/
theorem ordered (m : s.Ordered) :
    Uniform.endpoint.Lambda/Uniform.endpoint.Ibar^2 < s.surface.Lambda/s.surface.Ibar^2 ∧
    Uniform.endpoint.Qbar < s.surface.Qbar := by
  rw [← h.surface_eq]
  exact Stellar.mean_density h.motion h.endpt (h.mean m)

theorem decimals (m : s.Ordered) :
    40168765003264/10^16 < s.surface.Lambda/s.surface.Ibar^2 ∧
    1021242052548009419/10^18 < s.surface.Qbar :=
  ⟨Uniform.Digits.ratio.1.trans (h.ordered m).1,Uniform.Digits.spin.1.trans (h.ordered m).2⟩

end Regular
end KerrGaps.Hartle.Star
