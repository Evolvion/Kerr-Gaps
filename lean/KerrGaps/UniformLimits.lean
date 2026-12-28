import KerrGaps.UniformSpinError

/-!
# Surface limits along a family of regular uniform spheres

Only compactness convergence is prescribed. In particular no limits of
the perturbations, no bound on their central amplitudes and no boundary
layer convergence are assumptions.
-/

noncomputable section
namespace KerrGaps.Hartle.Saturation

open Set Filter Sharp Sharp.Power KerrGaps.Hartle.Star
open scoped Topology

variable {s : ℕ → Star}

structure Sequence (s : ℕ → Star) : Prop where
  regular : ∀ᶠ n in atTop, (s n).Homogeneous
  compact : Tendsto (fun n => (s n).surface.c) atTop (𝓝 (4/9))

namespace Sequence

variable (f : Sequence s)
include f

theorem ordered : ∀ᶠ n in atTop, (s n).Regular ∧ (s n).Ordered :=
  f.regular.mono fun _ h => ⟨h.toRegular,h.ordered⟩

theorem h_limit : Tendsto (fun n => (s n).surface.h) atTop (𝓝 (1/3)) := by
  have he := ((f.compact.const_mul 2).const_sub 1).sqrt
  rw [show (1:ℝ)-2*(4/9)=(1/3)^2 by norm_num,Real.sqrt_sq (by norm_num)] at he
  exact he

theorem t_limit : Tendsto (fun n => (s n).path.t (s n).stop) atTop (𝓝 (4/3)) := by
  have he := f.compact.div f.h_limit (by norm_num)
  rw [show ((4:ℝ)/9)/(1/3)=4/3 by norm_num] at he
  refine he.congr' (f.regular.mono fun n h => ?_)
  change (s n).surface.c/(s n).surface.h =
    ((s n).surface.c + (s n).f.d.P ((s n).u (s n).stop))/(s n).surface.h
  rw [h.toRegular.surface, add_zero]

theorem A_limit : Tendsto (fun n => (s n).path.A (s n).stop) atTop (𝓝 (5/3)) := by
  have he := f.h_limit.add f.t_limit
  rw [show (1:ℝ)/3+4/3=5/3 by norm_num] at he
  exact he

theorem j_limit : Tendsto (fun n => (s n).j (s n).stop) atTop (𝓝 (5/3)) := by
  have he := ((f.A_limit.sub f.t_limit).const_mul 2).const_add 1
  rw [show (1:ℝ)+2*(5/3-4/3)=5/3 by norm_num] at he
  exact he

theorem weight_limit : Tendsto (fun n => (s n).weight (s n).stop) atTop (𝓝 0) := by
  have he := ((f.j_limit.sub f.A_limit).div_const 2).rpow_const
    (p := (1:ℝ)/20) (Or.inr (by norm_num))
  rw [sub_self,zero_div,Real.zero_rpow (by norm_num)] at he
  exact he

theorem transfer {v u : ℕ → ℝ} {M L : ℝ} (h : Tendsto u atTop (𝓝 L))
    (bound : ∀ n, (s n).Homogeneous → |v n-u n| ≤ M*(s n).weight (s n).stop) :
    Tendsto v atTop (𝓝 L) := by
  have hz : Tendsto (fun n => v n-u n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (f.regular.mono bound)
    simpa only [mul_zero] using f.weight_limit.const_mul M
  simpa only [sub_add_cancel,zero_add] using hz.add h

theorem b_limit :
    Tendsto (fun n => b (s n).path (s n).stop) atTop (𝓝 (star.B (5/3))) :=
  f.transfer (M := 150) ((star.db _ (by constructor <;> norm_num :
    (5/3:ℝ) ∈ Ioo 1 3)).continuousAt.tendsto.comp f.j_limit) (fun _ hu => hu.b_error le_rfl)

theorem spin_limit :
    Tendsto (fun n => (s n).spin (s n).stop) atTop (𝓝 (star.Q (5/3))) :=
  f.transfer (M := Star.factor)
    ((Homogeneous.q_cont (by constructor <;> norm_num :
      (5/3:ℝ) ∈ Ioc 1 3)).tendsto.comp f.j_limit) (fun _ hu => hu.spin_error le_rfl)

theorem Y_limit : Tendsto (fun n => (s n).path.Y (s n).stop) atTop (𝓝 4) :=
  f.transfer (M := 650) tendsto_const_nhds (fun _ hu => hu.y_error le_rfl)

theorem T_limit : Tendsto (fun n => (s n).path.T (s n).stop) atTop (𝓝 ((5/3+1)^2)) := by
  have he := f.Y_limit.mul (f.t_limit.pow 2)
  rw [show (4:ℝ)*(4/3)^2=(5/3+1)^2 by norm_num] at he
  exact he.congr' (f.regular.mono fun _ h => div_mul_cancel₀ _ (pow_pos (h.tpos le_rfl) _).ne')

theorem W_limit : Tendsto (fun n => (s n).path.W (s n).stop) atTop
    (𝓝 (star.B (5/3)+2*(5/3))) := by
  exact (f.b_limit.add (f.A_limit.const_mul 2)).congr'
    (Eventually.of_forall fun _ => sub_add_cancel _ _)

end Sequence
end KerrGaps.Hartle.Saturation
