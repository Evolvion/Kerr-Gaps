import KerrGaps.UniformLimits

/-!
# Continuity of the matched quadrupole at the Buchdahl endpoint

The error bounds control projected variables. This step takes the
surface limit in the change of variables and the exterior matching
formula. All divisions at the limit have nonzero denominators.
-/

noncomputable section
namespace KerrGaps.Hartle.Saturation.Sequence

open Set Filter Sharp Sharp.Exterior Sharp.Power Legendre
open scoped Topology

variable {s : ℕ → Star} (f : Sequence s)
include f

theorem V_limit : Tendsto (fun n => V ((s n).path.A (s n).stop)) atTop (𝓝 (4/3)) := by
  rw [← Rigidity.Orbit.at_join.1]
  exact (V_deriv (by norm_num : (1:ℝ) < 5/3)).continuousAt.tendsto.comp f.A_limit

theorem H_limit : Tendsto (fun n => H ((s n).path.A (s n).stop)) atTop (𝓝 (1/3)) :=
  f.h_limit.congr' (f.regular.mono fun _ h => h.toRegular.surface_h.symm)

theorem eta : Tendsto (fun n => (s n).obs.η) atTop (𝓝 Uniform.endpoint.η) := by
  have he := (f.W_limit.div f.H_limit (by norm_num)).sub_const 4
  rw [show (star.B (5/3)+2*(5/3))/(1/3)-4=3*(star.B (5/3)+2) by ring] at he
  exact he

theorem tide : Tendsto (fun n => (s n).obs.t₂) atTop (𝓝 Uniform.endpoint.t₂) := by
  have he := f.T_limit.div ((f.H_limit.const_mul 2).mul (f.V_limit.pow 2)) (by norm_num)
  rw [show ((5/3:ℝ)+1)^2/(2*(1/3)*(4/3)^2)=6 by norm_num] at he
  exact he

theorem forced : Tendsto (fun n => (s n).obs.B₂) atTop (𝓝 Uniform.endpoint.B₂) := by
  have hp := (((f.A_limit.const_mul 2).add f.T_limit).mul
    (f.A_limit.sub f.V_limit)).div_const 3
  have hf := hp.add (f.T_limit.div (f.V_limit.const_mul 6) (by norm_num))
  have he := (f.spin_limit.sub hf).div (f.H_limit.pow 2) (by norm_num)
  rw [show ∀ x : ℝ, x/(1/3)^2=9*x from fun _ => by ring] at he
  exact he

theorem exterior : Tendsto (fun n => (s n).obs.Me) atTop (𝓝 Uniform.endpoint.Me) := by
  have d := Legendre.laws (by norm_num : (1:ℝ) < 5/3)
  have he := d.dV.continuousAt.tendsto.comp f.A_limit
  have hh := d.dH.continuousAt.tendsto.comp f.A_limit
  exact (he.add (f.tide.mul hh)).div (f.H_limit.pow 2) (by norm_num [Uniform.endpoint,referenceSurface])

theorem quadrupole :
    Tendsto (fun n => (s n).surface.Qbar) atTop (𝓝 Uniform.endpoint.Qbar) := by
  obtain ⟨hv,hh⟩ := Stellar.basis_pos (by norm_num : (1:ℝ)<5/3) (by norm_num)
  have had : Matching.Admissible Uniform.endpoint := Sharp.reference_admissible star hv hh
  have hc : Tendsto (fun n => (s n).obs.c) atTop (𝓝 Uniform.endpoint.c) :=
    f.compact.congr' (f.regular.mono fun _ h => congrArg Matching.Surface.c h.toRegular.surface_eq.symm)
  have he := ((f.forced.const_mul 36).div (f.eta.pow 2) (pow_pos had.η 2).ne').add_const 1
  have hg := (tendsto_const_nhds (x := (8:ℝ))).div (f.exterior.const_mul 5)
    (mul_pos (by norm_num) (Matching.exterior_pos had)).ne'
  have hl := (hg.mul (he.sub (f.tide.mul (hc.const_add 1)))).const_add 1
  exact hl.congr' (f.regular.mono fun _ h => congrArg Matching.Surface.Qbar h.toRegular.surface_eq)

end KerrGaps.Hartle.Saturation.Sequence
