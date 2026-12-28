import KerrGaps.UniformComparison

/-!
# Strict dipole bound with the actual uniform endpoint

The exterior expression is obtained by solving the inertia matching
formula for the dipole slope. The comparison needs no assumed barrier.
-/

noncomputable section
namespace KerrGaps.Uniform.Dipole

open Set Filter Sharp Sharp.Exterior Rigidity
open scoped Topology

def den (a : ℝ) := 1-2*(C a)^3*endpoint.Ibar
def outer (a : ℝ) := 3*H a/den a-1/H a

variable {a : ℝ}

theorem size (ha : a ∈ Ioc (1:ℝ) (5/3)) : 0 < den a ∧ den a < 3*(H a)^2 := by
  have g := Bridge.vacuum_geometry ha.1
  have hp : 0 < C a := g.posC
  have hm : C a ≤ 4/9 := (g.outer ha.2).2.1
  have hu := pow_le_pow_left₀ hp.le hm 3
  have he : C a = (1-H a^2)/2 := g.idC
  rw [den]
  constructor
  · have hb := mul_le_mul hu inertia.2 (by linarith only [inertia.1]) (by positivity)
    linarith only [hb]
  have hk : 1-8*(C a)^3 < 3*H a^2 := by
    rw [he]
    have h := mul_pos (pow_pos g.posH 4) (by nlinarith only [g.ltH,g.posH] : 0 < 3-H a^2)
    linarith only [h]
  linarith only [hk,mul_pos (pow_pos hp 3) (by linarith only [inertia.1] : 0 < endpoint.Ibar-4)]

theorem positive (ha : a ∈ Ioc (1:ℝ) (5/3)) : 0 < outer a := by
  rw [outer]
  apply sub_pos.mpr
  rw [div_lt_div_iff₀ (H_pos ha.1) (size ha).1]
  linarith only [(size ha).2]

theorem read (ha : a ∈ Ioc (1:ℝ) (5/3)) :
    Matching.dipoleInertia a (outer a) (H a) = endpoint.Ibar := by
  have g := Bridge.vacuum_geometry ha.1
  have hp := g.posH
  have hd := (size ha).1
  have hr : Ratio.residue (H a) (outer a) = den a := by
    rw [Ratio.residue,outer]
    field_simp
    ring
  rw [Ratio.inertia_formula g (positive ha),hr,den,C]
  have hv := g.pos
  field_simp
  ring

theorem mono (ha : 1 < a) {v w : ℝ} (hv : 0 < v) (hw : v < w) :
    Matching.dipoleInertia a v (H a) < Matching.dipoleInertia a w (H a) := by
  have g := Bridge.vacuum_geometry ha
  have hh := g.posH
  have hvac := g.pos
  rw [Ratio.inertia_formula g hv,Ratio.inertia_formula g (hv.trans hw)]
  refine div_lt_div_of_pos_right (sub_lt_sub_left ?_ _) (by positivity)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (by simpa only [add_lt_add_iff_right] using add_lt_add_right (mul_lt_mul_of_pos_right hw hh) 1)

theorem join : outer (5/3) = rotation.core (5/3) := by
  have ha : (5/3:ℝ) ∈ Ioc (1:ℝ) (5/3) := by constructor <;> norm_num
  have he : Matching.dipoleInertia (5/3) (outer (5/3)) (H (5/3)) =
      Matching.dipoleInertia (5/3) (rotation.core (5/3)) (H (5/3)) := by
    rw [read ha,Orbit.at_join.2]
    exact (RatioBridge.uniform_values Power.star).2
  have hb := rotation.core_pos (by constructor <;> norm_num : (5/3:ℝ) ∈ Ioc (1:ℝ) 3)
  exact le_antisymm (le_of_not_gt (fun h => he.symm.not_lt (mono ha.1 hb h)))
    (le_of_not_gt (fun h => he.not_lt (mono ha.1 (positive ha) h)))

theorem derivative_den (ha : 1 < a) :
    HasDerivAt den (-3*(1-den a)*H a/V a^2) a := by
  have g := Bridge.vacuum_geometry ha
  have hv := g.pos
  have hk : K (C a) = H a^2 := by rw [K,C,g.idC]; ring
  apply ((((C_deriv ha).pow 3).const_mul 2).mul_const endpoint.Ibar).const_sub 1 |>.congr_deriv
  rw [hk,den,C]
  norm_num
  field_simp

private theorem rate {d h v : ℝ} (hd : 0 < d) (hh : 0 < h) (hv : 0 < v)
    (he : h^2+2*h*v=1) :
    ((3*(-h/v))*d-3*h*(-3*(1-d)*h/v^2))/d^2-(0*h-1*(-h/v))/h^2 =
    -(2+((2*1-1)*(h+v)-4*1*v)*(3*h/d-1/h)-(3*h/d-1/h)^2)/v^2 := by
  field_simp
  linear_combination d*(d-6*h^2)*he

theorem derivative (ha : a ∈ Ioc (1:ℝ) (5/3)) :
    HasDerivAt outer (contactRate 1 2 a (outer a) (V a)) a := by
  have g := Bridge.vacuum_geometry ha.1
  have hv := g.pos
  have dh : HasDerivAt H (-H a/V a) a := by
    apply ((hasDerivAt_id' a).fun_sub (V_deriv ha.1)).congr_deriv
    rw [H]
    field_simp
    ring
  apply (((dh.const_mul 3).div (derivative_den ha.1) (size ha).1.ne').fun_sub
    ((hasDerivAt_const _ (1:ℝ)).div dh g.posH.ne')).congr_deriv
  rw [contactRate,(Ceiling.vacuum_delta hv g.vac).1,Axial.rate,outer]
  have he := rate (size ha).1 g.posH hv (by linarith only [g.idC])
  rw [show H a + V a = a by rw [H, sub_add_cancel]] at he
  exact he

theorem exterior : rotation.Exterior outer :=
  ⟨fun _ ha => positive ha,fun _ ha => derivative ha,join⟩

theorem center {p : Region.Path} {r : ℝ} (f : Region.Flow p r) :
    Tendsto (fun x => outer (p.A x)) atBot (𝓝 2) := by
  have hd := ((((C_center f).pow 3).const_mul 2).mul_const endpoint.Ibar).const_sub 1
  norm_num at hd
  have h := (((H_center f).const_mul 3).div hd one_ne_zero).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div (H_center f) one_ne_zero)
  norm_num at h
  simpa only [outer,den,one_div] using h

theorem flow {p : Region.Path} {r : ℝ} (f : Region.Flow p r) :
    Bounds.Flow 1 2 r p.A (b p) p.t where
  contA := f.ca
  contb := cont_b f
  contt := f.ct
  posA := f.posA
  posb _ hx := sub_pos.mpr (restrict f hx).b_pos
  post _ hx := (f.post _ hx).le
  dA x hx := (f.da x hx).congr_deriv (by rw [Region.rateA,Axial.delta];ring)
  db x hx := (db f x hx).congr_deriv (by rw [Coupling.bRate,s,Axial.rate];ring)

end KerrGaps.Uniform.Dipole

namespace KerrGaps.Hartle.Star.Regular

open KerrGaps.Uniform Sharp

theorem inertia {s : Star} (h : s.Regular) (m : s.Ordered) :
    Uniform.endpoint.Ibar < s.surface.Ibar := by
  have ha := h.low le_rfl
  have hu := h.boundary_A m
  have he := Dipole.exterior.lower h.flow (Dipole.flow h.flow) (h.control_lt m) hu
    (db_center h.flow) (Dipole.center h.flow) (by norm_num [rotation])
  rw [← h.surface_eq,obs,Stellar.matched_inertia h.flow _ h.endpt,← Dipole.read ⟨ha,hu⟩]
  apply Dipole.mono ha (Dipole.positive ⟨ha,hu⟩)
  exact sub_pos.mp (by simpa only [rotation,one_mul] using he)

end KerrGaps.Hartle.Star.Regular
