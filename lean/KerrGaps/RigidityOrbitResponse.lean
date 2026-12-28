import KerrGaps.UniformAxial
import KerrGaps.RigidityOrbit
import KerrGaps.RigidityConclusion

/-!
# All four reference solutions on the same incoming orbit

The regular power series of the two axial quadrupoles pick the
positive stationary roots at the infinite-past endpoint. The dipole
is the same one used for the sharp spin comparison. The electric
solution is the explicit uniform flux.
-/

noncomputable section
namespace KerrGaps.Rigidity.Orbit

open Set Filter Sharp Sharp.Power Sharp.Exterior
open scoped Topology

def dip (x : ℝ) : ℝ := star.B (A x)
def flux (x : ℝ) : ℝ := (A x + 1)^2
def axial (m : Mode) (x : ℝ) : ℝ := series m.coeff (w x)

variable {x : ℝ}

theorem dipole_law :
    (Law.axial 1 2).Solution A (fun x => control (A x)) dip 2 where
  cont x hx := ((star.db _ (inside hx)).comp x (A_deriv hx)).continuousAt.continuousWithinAt
  range x hx := by
    obtain ⟨hl,hu⟩ := Tube.ref_b star (A_range hx)
    change star.B (A x) ∈ _
    constructor <;> linarith
  deriv x hx := by
    have ha := inside hx.le
    have h := (star.db _ ha).comp x (A_deriv hx.le)
    apply h.hasDerivWithinAt.congr_deriv
    have he := star.eqB _ ha
    rw [Law.axial_eq,drift,control_core (A_range hx.le).1,dip]
    unfold Spin.coreFlow at he
    have hp := zero_lt_one.trans ha.1
    field_simp
    linarith only [he]

theorem electric_law :
    Law.electric.Solution A (fun x => control (A x)) flux 36 where
  cont := (A_cont.add continuousOn_const).pow 2
  range x hx := by
    have hl := inside hx
    unfold flux
    constructor
    · positivity
    · nlinarith only [hl.1,hl.2]
  deriv x hx := by
    have hl := A_range hx.le
    have ha := zero_lt_one.trans (inside hx.le).1
    apply (((A_deriv hx.le).add_const 1).fun_pow 2).hasDerivWithinAt.congr_deriv
    rw [drift,control_core hl.1, Law.electric_eq ha (by positivity),flux]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring

theorem axial_law (σ : ℝ) (m : Mode) (hm : Major m.coeff 2)
    (hu : m.μ = 3+2*σ) (he : m.α^2 + m.μ*m.α = 5+σ) (hs : Magnetic.State σ) :
    Magnetic.Motion σ A (fun x => control (A x)) (axial m) 0 := by
  have hh (z : ℝ) (hz : z ≤ 0) : |w z| < 1/2 := by
    rw [abs_of_pos (w_range hz).1]
    exact (w_range hz).2.trans_lt (by norm_num)
  refine Magnetic.Motion.singular hs ?_ ?_ (u := m.α) ?_ m.pos ?_
  · intro z hz
    exact (((hm.regular (hh z hz)).1).comp z (w_deriv hz)).continuousAt.continuousWithinAt
  · intro z hz
    apply (((hm.regular (hh z hz.le)).1).comp z (w_deriv hz.le)).hasDerivWithinAt.congr_deriv
    have hr := m.equation he hm (hh z hz.le)
    rw [hu] at hr
    rw [Law.axial_eq,control_core (A_range hz.le).1,axial]
    have ha := zero_lt_one.trans (inside hz.le).1
    field_simp
    unfold A
    linarith only [hr]
  · have hb := (hm.regular (by norm_num : |(0:ℝ)| < 1/2)).1.continuousAt.tendsto.comp w_past
    rw [at_zero, m.zero] at hb
    exact hb
  · rw [Law.axial_eq,← he,hu]
    ring

theorem incoming : Bridge.Incoming A dip flux (axial Mode.static) (axial Mode.irrotational) where
  cont := A_cont
  range x hx := ⟨(inside hx).1.le,(inside hx).2.le⟩
  rate _ hx := (A_deriv hx.le).hasDerivWithinAt
  dipole := dipole_law
  positive_i := ⟨1/3,by norm_num,fun _ hz => (Tube.ref_b star (A_range hz)).1.le⟩
  electric := electric_law
  positive_l := ⟨1,by norm_num,fun z hz => by unfold flux; nlinarith only [(inside hz).1]⟩
  static := axial_law _ _ Mode.static_major (by norm_num [Mode.static])
    (by norm_num; exact Mode.static_eq) (Or.inl rfl)
  irrotational := axial_law _ _ Mode.irrotational_major (by norm_num [Mode.irrotational])
    (by norm_num; exact Mode.irrotational_eq) (Or.inr rfl)

theorem at_join : V (5/3) = 4/3 ∧ H (5/3) = 1/3 := by
  have h : (1:ℝ) < 5/3 := by norm_num
  have hv : V (5/3) = 4/3 := by nlinarith only [V_pos h,V_square h]
  exact ⟨hv,by rw [H,hv]; norm_num⟩

theorem inertia_join : Bridge.inertiaAt A dip = Uniform.endpoint.Ibar := by
  rw [Bridge.inertiaAt,dip,A_zero,at_join.2]
  exact (RatioBridge.uniform_values star).2.symm

theorem electric_join : Bridge.tidalAt A flux = Uniform.endpoint.Lambda := by
  rw [Bridge.tidalAt,flux,A_zero,at_join.1,show ((5:ℝ)/3+1)^2=64/9 by norm_num]
  exact (Ratio.joinL_formula _ Ratio.join_primitive).trans (RatioBridge.uniform_values star).1.symm

/-- S in the exterior convention G−S F, evaluated at the same join. -/
def staticValue : ℝ := Magnetic.read 1 (5/3) (series Mode.static.coeff (1/3))
def irrotationalValue : ℝ := Magnetic.read (-1) (5/3) (series Mode.irrotational.coeff (1/3))

end KerrGaps.Rigidity.Orbit
