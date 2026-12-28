import KerrGaps.RigidityOrbitResponse

/-!
# Radius of the explicit uniform reference

In units of the limiting mass, y²/(9/4)² is the ratio of 1−h²
to its surface value 8/9. In particular y(0)=9/4.
-/

noncomputable section
namespace KerrGaps.Rigidity.Orbit

open Set Filter Sharp Sharp.Exterior

def radial (x : ℝ) : ℝ := 9/2*w x*(1-w x)
def Y (x : ℝ) : ℝ := 9/4*Real.sqrt (radial x)

variable {x : ℝ}

theorem radial_pos (hx : x ≤ 0) : 0 < radial x := by
  obtain ⟨hl,hu⟩ := w_range hx
  have hp : 0 < 1-w x := by linarith
  unfold radial
  positivity

theorem Y_zero : Y 0 = 9/4 := by norm_num [Y,radial,w_zero]

theorem Y_deriv (hx : x ≤ 0) : HasDerivAt Y (Y x * metric (A x) / A x) x := by
  have h := w_deriv hx
  have hr := radial_pos hx
  have hv := Real.sqrt_pos.mpr hr
  have ha := zero_lt_one.trans (inside hx).1
  apply ((((h.const_mul (9/2)).fun_mul (h.const_sub 1)).sqrt hr.ne').const_mul
    (9/4)).congr_deriv
  rw [show 9/2*w x*(1-w x) = radial x from rfl, metric_core (A_range hx).1,Y]
  field_simp
  rw [Real.sq_sqrt hr.le]
  unfold radial A
  ring

theorem arc : SphereArc A Y 0 where
  past := le_rfl
  joinA := A_zero
  joinY := Y_zero
  before _ hx := (A_range hx).1
  radius :=
    ⟨fun _ hx => (Y_deriv hx).continuousAt.continuousWithinAt,
     fun _ hx => mul_pos (by norm_num) (Real.sqrt_pos.mpr (radial_pos hx)),
     fun _ hx => (Y_deriv hx.le).hasDerivWithinAt⟩

theorem normalization : Y 0 = 1 / C (A 0) := by
  rw [Y_zero,C,A_zero,at_join.1,at_join.2]
  norm_num

end KerrGaps.Rigidity.Orbit
