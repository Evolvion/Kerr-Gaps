import KerrGaps.RigidityOrbitRadius

/-!
# A spin close to the sharp level forces a last crossing

If A never exceeds 5/3 then the purely exterior barrier at
21243/10⁶ applies from the regular center to the surface. The actual
surface has A < 5/3 by the mean-density ceiling, so the last crossing
exists by compactness, regardless of earlier recrossings.
-/

noncomputable section
namespace KerrGaps.Rigidity

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

/-- An unshifted class B trajectory in the normalized clock. -/
structure Model (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Prop
    extends SpinBounds.Motion p q r where
  mean : RatioBridge.Mean p r
  energy : ∀ x < r, ((p.A x)^2 - 1 - (p.t x)^2)/2 ≤ p.matter x
  endpt : p.t r = V (p.A r)

def threshold : ℝ := 1 + 21243/1000000

theorem below_threshold : Uniform.endpoint.Qbar < threshold := by
  unfold threshold
  linarith only [Uniform.spin.2]

structure Cut (p : Region.Path) (r z : ℝ) : Prop where
  time : z ≤ r
  at_join : p.A z = 5/3
  low : ∀ x ∈ Icc z r, p.A x ≤ 5/3

namespace Model

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} (m : Model p q r)
include m

theorem low_surface : p.A r < 5/3 := by
  have h := RatioBridge.strict_cap m.flow m.mean r le_rfl
  rw [m.endpt,s] at h
  have hl := m.flow.low r le_rfl
  have h' := pow_lt_pow_left₀ h (V_pos hl).le (by decide : 2 ≠ 0)
  nlinarith only [h',hl,V_square hl]

theorem outer_level (h : ∀ x < r, p.A x ≤ 5/3) :
    threshold < (Stellar.surface p q r).Qbar := by
  have tr := Stellar.trace m.flow q m.endpt
  have hh : 0 < gap .bare p q vA hA (fun _ => 21243/1000000) r := by
    apply m.toMotion.fixed
    intro x hx
    obtain ⟨hl,hu⟩ := Legendre.joint_chart (m.toMotion.geometry hx)
    have he := Source.outer_endpoints (m.toMotion.box hx)
      (m.toMotion.outer_beta hx (h x hx)) one_pos
      (show 0 ≤ (21243:ℝ)/1000000 ∧ (21243:ℝ)/1000000 ≤ 21243/1000000 by norm_num) hl hu
    exact (fixed_sign m.flow hx (m.pressure x hx).le .bare vA hA _
      (SpinBounds.core_sign he)).2 (m.pressure x hx)
  have he : gap .bare p q vA hA (fun _ => 21243/1000000) r =
      (Stellar.surface p q r).Qp - (Stellar.surface p q r).bareLevel (21243/1000000) := by
    simpa only [gap, physical, add_zero, outerGap] using tr.gap (21243/1000000)
  rw [he] at hh
  exact Matching.spin_bound tr.adm (sub_pos.mp hh)

theorem crossing (obs : (Stellar.surface p q r).Qbar ≤ threshold) : ∃ z, Cut p r z := by
  have hh : ∃ x < r, 5/3 < p.A x := by
    by_contra! h
    exact (m.outer_level h).not_ge obs
  obtain ⟨x,hx,high⟩ := hh
  have hc : ContinuousOn p.A (Icc x r) := m.flow.ca.mono Icc_subset_Iic_self
  let S := Icc x r ∩ p.A ⁻¹' ({5/3} : Set ℝ)
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hx.le hc
    (show (5/3:ℝ) ∈ Icc (p.A r) (p.A x) from ⟨m.low_surface.le,high.le⟩)
  obtain ⟨z,hz,hmax⟩ := hs.exists_isMaxOn ⟨a,ha,he⟩ (continuousOn_id)
  have hz' : p.A z = 5/3 := hz.2
  refine ⟨z,hz.1.2,hz',?_⟩
  intro u hu
  by_contra! hu'
  have hu₀ : z < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact hu'.ne hz'.symm)
  obtain ⟨v,hv,he'⟩ := intermediate_value_Icc' hu.2 (m.flow.ca.mono Icc_subset_Iic_self)
    (show (5/3:ℝ) ∈ Icc (p.A r) (p.A u) from ⟨m.low_surface.le,hu'.le⟩)
  have hv' : v ∈ S := ⟨⟨hz.1.1.trans (hu.1.trans hv.1),hv.2⟩,he'⟩
  exact (hu₀.trans_le hv.1).not_ge (hmax hv')

end Model

end KerrGaps.Rigidity
