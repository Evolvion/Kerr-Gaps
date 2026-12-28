import KerrGaps.MagneticArc
import KerrGaps.UniformInertia
import KerrGaps.HartleDominant

/-!
# The six strict bounds in the ordered column of Table I

Each quantity is read at the same physical surface. Magnetic
perturbations are needed only for the two magnetic conclusions.
No assertion about existence of stars or saturation is implicit.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Regular

open Set Filter Sharp Rigidity Rigidity.Magnetic
open KerrGaps.Uniform (static irrotational)
open KerrGaps.Uniform.MagneticArc

variable {s : Star} (h : s.Regular) (m : s.Ordered)
include h m

theorem electric : Uniform.endpoint.Lambda < s.surface.Lambda := by
  have hi : 0 < Uniform.endpoint.Ibar := by linarith only [Uniform.Digits.inertia.1]
  have hs := h.inertia m
  have hl : 0 < Uniform.endpoint.Lambda := by linarith only [Uniform.Digits.electric.1]
  have ha := (div_lt_div_iff₀ (pow_pos hi 2) (pow_pos (hi.trans hs) 2)).mp (h.ordered m).1
  apply lt_of_mul_lt_mul_right _ (pow_pos hi 2).le
  exact lt_trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hi.le (by decide : 2 ≠ 0)) hl) ha

theorem axial_flow {d : Mode} {σ : ℝ} (w : d.Regular s σ) (hs : State σ) :
    Bounds.Flow σ (5+σ) s.stop s.path.A (d.slope s σ) s.path.t := by
  have u := w.motion h hs
  have f := h.flow
  refine ⟨f.ca,u.cont,f.ct,f.posA,?_,fun _ hx => (f.post _ hx).le,?_,?_⟩
  · intro x hx
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (u.range hs ?_ ?_ hx).1
    · exact fun _ hy => ⟨(f.low _ hy).le,(f.high _ hy).le⟩
    intro z hz
    refine ⟨(f.post _ hz).le,?_⟩
    have hc := RatioBridge.strict_cap f (h.mean m) z hz
    unfold Sharp.s at hc
    linarith only [hc,f.low _ hz]
  · exact fun x hx => (f.da x hx).congr_deriv (by rw [Region.rateA,Axial.delta];ring)
  · exact fun x hx => (u.deriv x hx).congr_deriv (Law.axial_eq _ _ _ _ _)

theorem static_bound {d : Mode} (w : d.Regular s 1) :
    Orbit.staticValue < d.observed s 1 := by
  have fl : Bounds.Flow static.σ static.n s.stop s.path.A (d.slope s 1) s.path.t := by
    simpa only [static,show (5:ℝ)+1=6 by norm_num] using h.axial_flow m w (.inl rfl)
  have he := static_arc.lower h.flow fl (h.control_lt m) (h.boundary_A m)
    (w.slope_center h) (center h.flow _ _) (by norm_num [static])
  have ho := Uniform.MagneticArc.order (.inl rfl) ⟨h.low le_rfl,h.boundary_A m⟩ (fl.posb _ le_rfl)
    (by linarith only [Uniform.Digits.static_value.2] : Orbit.staticValue < 1/10) he
  rw [one_mul,one_mul] at ho
  exact ho

theorem irrotational_bound {d : Mode} (w : d.Regular s (-1)) :
    -Orbit.irrotationalValue < -d.observed s (-1) := by
  have fl : Bounds.Flow irrotational.σ irrotational.n s.stop s.path.A
      (d.slope s (-1)) s.path.t := by
    simpa only [irrotational,show (5:ℝ)+ -1=4 by norm_num] using h.axial_flow m w (.inr rfl)
  have he := irrotational_arc.lower h.flow fl (h.control_lt m) (h.boundary_A m)
    (w.slope_center h) (center h.flow _ _) (by norm_num [irrotational])
  have ho := Uniform.MagneticArc.order (.inr rfl) ⟨h.low le_rfl,h.boundary_A m⟩ (fl.posb _ le_rfl)
    (by linarith only [Uniform.Digits.irrotational_value.1] : Orbit.irrotationalValue < 1/10) he
  rw [neg_one_mul,neg_one_mul] at ho
  exact ho

theorem table {d e : Mode} (wp : d.Regular s 1) (wm : e.Regular s (-1)) :
    Uniform.endpoint.Qbar-1 < s.surface.Qbar-1 ∧
    Uniform.endpoint.Ibar-4 < s.surface.Ibar-4 ∧
    Uniform.endpoint.Lambda < s.surface.Lambda ∧
    Uniform.endpoint.Lambda/Uniform.endpoint.Ibar^2 < s.surface.Lambda/s.surface.Ibar^2 ∧
    Orbit.staticValue < d.observed s 1 ∧
    -Orbit.irrotationalValue < -e.observed s (-1) :=
  ⟨sub_lt_sub_right (h.ordered m).2 _,sub_lt_sub_right (h.inertia m) _,
    h.electric m,(h.ordered m).1,h.static_bound m wp,h.irrotational_bound m wm⟩

end KerrGaps.Hartle.Star.Regular
