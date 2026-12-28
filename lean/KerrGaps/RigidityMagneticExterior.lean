import KerrGaps.RigidityMagneticBasis

/-!
# Normalization of the magnetic quadrupole basis

Here x=r/M is the independent variable. Both solutions satisfy the
same second order exterior equation, the Wronskian is 5, and x²F → 1.
Their logarithmic slopes give exactly the basis used at a matching cut.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Filter Sharp Sharp.Exterior
open Bridge (vacuum_geometry)
open scoped Topology

namespace Radial

def Gx (x : ℝ) : ℝ := x^2*(x-2)
def dGx (x : ℝ) : ℝ := 3*x^2-4*x
def Fx (x : ℝ) : ℝ := Gx x*ratio (1/x)
def dFx (x : ℝ) : ℝ := dGx x*ratio (1/x)-5/Gx x

variable {x : ℝ}

theorem Gx_pos (hx : 2 < x) : 0 < Gx x :=
  mul_pos (pow_pos (lt_trans (by norm_num) hx) _) (sub_pos.mpr hx)

theorem wronskian (hx : 2 < x) : dGx x*Fx x - dFx x*Gx x = 5 := by
  have hg := Gx_pos hx
  unfold Fx dFx
  field_simp
  ring

theorem Gx_deriv (x : ℝ) : HasDerivAt Gx (dGx x) x := by
  have h := hasDerivAt_id' x
  apply ((h.fun_pow 2).fun_mul (h.sub_const 2)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold dGx
  ring

theorem Gx_second (x : ℝ) : HasDerivAt dGx (6*x-4) x := by
  have h := hasDerivAt_id' x
  apply (((h.fun_pow 2).const_mul 3).fun_sub (h.const_mul 4)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem k_deriv (hx : 2 < x) :
    HasDerivAt (fun y => ratio (1/y)) (-5/(Gx x)^2) x := by
  have hp : 0 < x := by linarith
  have he : 0 < x-2 := sub_pos.mpr hx
  have hc : 1/x < 1/2 := by rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
  have h := (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hp.ne'
  apply ((ratio_deriv hc).comp x h).congr_deriv
  rw [show 1-2*(1/x) = (x-2)/x by field_simp]
  unfold Gx
  field_simp [he.ne']
  ring

theorem Fx_deriv (hx : 2 < x) : HasDerivAt Fx (dFx x) x := by
  have hg := Gx_pos hx
  apply ((Gx_deriv x).fun_mul (k_deriv hx)).congr_deriv
  unfold dFx
  field_simp
  ring

theorem Fx_second (hx : 2 < x) :
    HasDerivAt dFx ((6*x-4)*ratio (1/x)) x := by
  have hg := Gx_pos hx
  apply (((Gx_second x).fun_mul (k_deriv hx)).fun_sub
    ((hasDerivAt_const x (5:ℝ)).fun_div (Gx_deriv x) hg.ne')).congr_deriv
  ring

/-- The Regge--Wheeler equation with ℓ=2 in units of ADM mass. -/
def Solution (y dy : ℝ → ℝ) : Prop :=
  ∀ x > 2, HasDerivAt y (dy x) x ∧
    ∃ ddy, HasDerivAt dy ddy x ∧ x*(x-2)*ddy = (6-4/x)*y x

theorem growing : Solution Gx dGx := by
  intro x hx
  have hp : 0 < x := by linarith
  refine ⟨Gx_deriv x,_,Gx_second x,?_⟩
  unfold Gx
  field_simp

theorem decaying : Solution Fx dFx := by
  intro x hx
  have hp : 0 < x := by linarith
  refine ⟨Fx_deriv hx,_,Fx_second hx,?_⟩
  unfold Fx Gx
  field_simp

theorem norm_bounds (hx : 2 < x) :
    1-2*(1/x) ≤ x^2*Fx x ∧ x^2*Fx x ≤ 1/(1-2*(1/x)) := by
  have hp : 0 < x := by linarith
  have hc : 1/x < 1/2 := by rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
  have he : 0 < 1-2*(1/x) := by linarith
  obtain ⟨hl,hu,_⟩ := ratio_bounds (by positivity) hc
  have h : x^2*Fx x = x^5*(1-2*(1/x))*ratio (1/x) := by
    unfold Fx Gx
    field_simp
  rw [h]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ x^5*(1-2*(1/x))))
    apply le_of_eq
    field_simp
  · apply le_trans (mul_le_mul_of_nonneg_left hu.le (by positivity)) _
    apply le_of_eq
    generalize hq : 1-2*(1/x) = k at he ⊢
    field_simp

theorem normalization : Tendsto (fun x => x^2*Fx x) atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hl : Tendsto (fun x : ℝ => 1-2*(1/x)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (hi.const_mul 2).const_sub 1
  have hu : Tendsto (fun x : ℝ => 1/(1-2*(1/x))) atTop (𝓝 1) := by
    simpa only [one_div,inv_one] using hl.inv₀ one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_gt_atTop 2).mono fun _ h => (norm_bounds h).1)
    ((eventually_gt_atTop 2).mono fun _ h => (norm_bounds h).2)

private theorem flat {f : ℝ → ℝ} (hd : ∀ y > 2, HasDerivAt f 0 y)
    {a b : ℝ} (ha : 2 < a) (hab : a ≤ b) : f a = f b := by
  rcases hab.eq_or_lt with rfl | hl
  · rfl
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hl
    (fun _ h => (hd _ (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (ha.trans h.1))
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hl).ne'
  exact (sub_eq_zero.mp hz).symm

private theorem scale_inf : Tendsto (fun x => x^2*Gx x) atTop atTop := by
  refine tendsto_atTop.2 fun u => (eventually_ge_atTop (max 3 u)).mono ?_
  intro x hx
  obtain ⟨h,h'⟩ := max_le_iff.mp hx
  have hp : 1 ≤ x^2 := by nlinarith
  have hg : 1 ≤ Gx x := one_le_mul_of_one_le_of_one_le hp (by linarith)
  exact (h'.trans (show x ≤ x^2 by nlinarith)).trans
    (le_mul_of_one_le_right (sq_nonneg _) hg)

/-- The exterior equation and the coefficient at infinity uniquely
determine the solution and its derivative. No derivative asymptotics
or evaluation of special functions are needed. -/
theorem Solution.unique {y dy : ℝ → ℝ} (h : Solution y dy)
    (hn : Tendsto (fun x => x^2*y x) atTop (𝓝 1)) (hx : 2 < x) :
    y x = Fx x ∧ dy x = dFx x := by
  let w := fun z => dGx z*y z - dy z*Gx z
  have dw (z : ℝ) (hz : 2 < z) : HasDerivAt w 0 z := by
    obtain ⟨hy,ddy,hd,he⟩ := h z hz
    obtain ⟨hg,ddg,hg',he'⟩ := growing z hz
    apply ((hg'.fun_mul hy).fun_sub (hd.fun_mul hg)).congr_deriv
    have hu : 0 < z*(z-2) := mul_pos (by linarith) (sub_pos.mpr hz)
    apply mul_left_cancel₀ hu.ne'
    linear_combination y z * he' - Gx z * he
  let k := w x/5
  let diff := fun z => y z/Gx z-k*ratio (1/z)
  have d (z : ℝ) (hz : 2 < z) : HasDerivAt diff 0 z := by
    have hg := Gx_pos hz
    have hw : w x = w z := by
      rcases le_total x z with hh|hh
      · exact flat dw hx hh
      · exact (flat dw hz hh).symm
    apply ((((h z hz).1).fun_div (Gx_deriv z) hg.ne').fun_sub
      ((k_deriv hz).const_mul k)).congr_deriv
    unfold k
    field_simp
    unfold w at hw
    linear_combination hw
  have lim : Tendsto (fun z => y z/Gx z) atTop (𝓝 0) := by
    apply (hn.div_atTop scale_inf).congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    have hp : 0 < z := by linarith
    field_simp
  have hi : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0))
  have lk := ((ratio_deriv (by norm_num : (0:ℝ) < 1/2)).continuousAt.tendsto.comp hi).const_mul k
  rw [ratio_zero,mul_zero] at lk
  have ld : Tendsto diff atTop (𝓝 0) := by
    simpa only [sub_zero,diff,Function.comp_apply] using lim.sub lk
  have he (z : ℝ) (hz : 2 < z) : y z = k*Fx z := by
    have hc : Tendsto diff atTop (𝓝 (diff z)) := tendsto_const_nhds.congr'
      ((eventually_ge_atTop z).mono (fun _ ht => flat d hz ht))
    have hr := sub_eq_zero.mp (tendsto_nhds_unique hc ld : diff z = 0)
    change y z/Gx z = k*ratio (1/z) at hr
    rw [(div_eq_iff (Gx_pos hz).ne').mp hr]
    unfold Fx
    ring
  have hk : k = 1 := by
    have hu : Tendsto (fun z => z^2*y z) atTop (𝓝 (k*1)) := by
      apply (normalization.const_mul k).congr'
      filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
      rw [he z hz]
      ring
    simpa only [mul_one] using tendsto_nhds_unique hu hn
  have hy : y x = Fx x := by rw [he x hx,hk,one_mul]
  have hw : w x = 5 := by unfold k at hk; linarith
  unfold w at hw
  rw [hy] at hw
  refine ⟨hy,mul_right_cancel₀ (Gx_pos hx).ne' ?_⟩
  linarith only [hw,wronskian hx]

end Radial

open Radial

variable {A : ℝ}

theorem radius (ha : 1 < A) : 2 < 1/C A := by
  obtain ⟨l,u⟩ := Legendre.C_range ha
  exact (lt_div_iff₀ l).mpr (by linarith)

theorem basis_eq (ha : 1 < A) : Gx (1/C A) = G A ∧ Fx (1/C A) = F A := by
  have hk : 1-2*C A = (H A)^2 := by unfold C; linarith only [(vacuum_geometry ha).idC]
  have hc := (Legendre.C_range ha).1
  have hg : Gx (1/C A) = G A := by
    unfold Gx G
    rw [← hk]
    field_simp
  exact ⟨hg,by unfold Fx F coeff; rw [hg,one_div_one_div]⟩

theorem grow_projection (σ : ℝ) (ha : 1 < A) :
    Vacuum.project σ A (H A) (G A) (1/C A*dGx (1/C A)) = grow σ A := by
  have hh := H_pos ha
  have hc := (Legendre.C_range ha).1
  have hd : 1/C A*dGx (1/C A)/G A = (3-4*C A)/(H A)^2 := by
    unfold dGx G
    field_simp
  have hk : 1-2*C A = (H A)^2 := by unfold C; linarith only [(vacuum_geometry ha).idC]
  have hm : 3-4*C A = 3*(H A)^2+2*C A := by linarith only [hk]
  unfold Vacuum.project
  rw [hd,hm]
  unfold C grow
  field_simp
  unfold H
  ring

theorem decay_projection (σ : ℝ) (ha : 1 < A) :
    Vacuum.project σ A (H A) (F A) (1/C A*dFx (1/C A)) = decay σ A := by
  have hg := G_pos ha
  have hf := F_pos ha
  have hk := (coeff_bounds ha).1
  have hh := H_pos ha
  have hv := V_pos ha
  have hw := wronskian (radius ha)
  rw [(basis_eq ha).1,(basis_eq ha).2] at hw
  have hp := Vacuum.project_sub σ A (H A) hg hf (1/C A*dGx (1/C A)) (1/C A*dFx (1/C A))
  rw [grow_projection σ ha,mul_assoc (1/C A),mul_assoc (1/C A),← mul_sub,hw] at hp
  have he : H A*(1/C A*5)/(G A*F A) = D A/coeff A := by
    unfold F G C D
    field_simp
  unfold decay
  linarith only [hp,he]

/-- Exterior data in the original radial normalization. If the measured
mode is aG+dY at the cut, the returned coefficient is S = -d/a. The
nonzero growing amplitude is a conclusion. -/
theorem exterior_value {σ b a d : ℝ} (hs : State σ) (ha : 1 < A)
    {Y dY : ℝ → ℝ} (hY : Solution Y dY)
    (hy : Tendsto (fun x => x^2*Y x) atTop (𝓝 1)) (hb : 0 < b)
    (hn : a*Gx (1/C A)+d*Y (1/C A) ≠ 0)
    (he : b = Vacuum.project σ A (H A) (a*Gx (1/C A)+d*Y (1/C A))
      (1/C A*(a*dGx (1/C A)+d*dY (1/C A)))) :
    a ≠ 0 ∧ read σ A b = -d/a := by
  obtain ⟨hu,hv⟩ := hY.unique hy (radius ha)
  rw [hu,(basis_eq ha).1,(basis_eq ha).2] at hn he
  rw [hv, mul_add, mul_left_comm (1/C A) a, mul_left_comm (1/C A) d] at he
  have hf : Vacuum.project σ A (H A) (F A) (1/C A*dFx (1/C A)) < 0 := by
    rw [decay_projection σ ha]
    exact decay_neg hs ha
  have hp := hb
  rw [he] at hp
  obtain ⟨h₁,h₂⟩ := Vacuum.readout_combination (G_pos ha) (F_pos ha) hn hf hp
  rw [← he,grow_projection σ ha,decay_projection σ ha] at h₂
  exact ⟨h₁,(basis_value hs ha b).symm.trans h₂⟩

end KerrGaps.Rigidity.Magnetic
end
