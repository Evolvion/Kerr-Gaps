import KerrGaps.LegendreBounds
import KerrGaps.SharpExteriorOrbit

/-!
# Legendre differential equations and continuity in the exterior chart

The compactness c and redshift square k are q/(1+q) and (1-q)/(1+q).
Here q = V/A and ξ = 1/q. We first prove the compactness derivatives
and then compose with the radial chart of the quadrupole comparison.
-/

noncomputable section
namespace KerrGaps.Legendre

open Sharp Sharp.Exterior Set

variable {z c q A : ℝ}

/-- The third derivative of Q₂ in the real exterior interval. -/
theorem third_derivative (hz : 1 < z) : HasDerivAt Q₂ (-8/(z^2-1)^3) z := by
  have hd : 0 < z^2-1 := by nlinarith
  have hi := hasDerivAt_id' z
  have hs := (hi.fun_pow 2).sub_const 1
  have hm := (hi.const_mul 3).fun_div hs hd.ne'
  have hn := (hi.const_mul 2).fun_div (hs.fun_pow 2) (pow_ne_zero _ hd.ne')
  unfold Q₂
  apply ((((log_derivative hz).const_mul (3/2)).fun_sub hm).fun_add hn).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem third_relation (hz : 1 < z) :
    HasDerivAt Q₂ (4*(Q₁ z-z*Q₂ z)/(z^2-1)) z := by
  have hd : 0 < z^2-1 := by nlinarith
  apply (third_derivative hz).congr_deriv
  unfold Q₁ Q₂
  field_simp
  ring

def ξ (c : ℝ) : ℝ := 1/c-1
def vC (c : ℝ) : ℝ := -2*K c*Q₁ (ξ c)/c^4
def hC (c : ℝ) : ℝ := (K c)^2*Q₂ (ξ c)/c^5

theorem xi_eq (hc : 0 < c) : ξ c = (1-c)/c := by
  unfold ξ
  field_simp

theorem xi_square (hc : 0 < c) : ξ c^2-1 = K c / c^2 := by
  unfold ξ K
  field_simp
  ring

theorem xi_deriv (hc : 0 < c) : HasDerivAt ξ (-1/c^2) c := by
  apply (((hasDerivAt_const c (1:ℝ)).fun_div (hasDerivAt_id' c) hc.ne').sub_const 1).congr_deriv
  ring

theorem xi_high (hc : 0 < c) (hu : c < 1/2) : 1 < ξ c := by
  rw [xi_eq hc]
  exact (lt_div_iff₀ hc).mpr (by linarith)

theorem key_deriv (c : ℝ) : HasDerivAt K (-2) c := by
  apply (((hasDerivAt_id' c).const_mul 2).const_sub 1).congr_deriv
  ring

theorem vC_deriv (hc : 0 < c) (hu : c < 1/2) :
    HasDerivAt vC ((2*hC c-(4-6*c)*vC c)/(c*K c)) c := by
  have hk : 0 < 1-2*c := by linarith
  have he := (second_derivative (xi_high hc hu)).comp c (xi_deriv hc)
  have hn := ((key_deriv c).const_mul (-2)).fun_mul he
  apply (hn.fun_div ((hasDerivAt_id' c).fun_pow 4) (pow_ne_zero _ hc.ne')).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, Function.comp_apply]
  unfold vC hC K
  field_simp
  ring

theorem hC_deriv (hc : 0 < c) (hu : c < 1/2) :
    HasDerivAt hC ((2*vC c-hC c)/c) c := by
  have hk : 0 < 1-2*c := by linarith
  have he := (third_relation (xi_high hc hu)).comp c (xi_deriv hc)
  have hn := ((key_deriv c).fun_pow 2).fun_mul he
  apply (hn.fun_div ((hasDerivAt_id' c).fun_pow 5) (pow_ne_zero _ hc.ne')).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, Function.comp_apply, pow_one]
  rw [xi_square hc]
  unfold vC hC K ξ
  field_simp
  ring

theorem compact_laws (hc : 0 < c) (hu : c < 1/2) :
    c*K c*deriv vC c = 2*hC c-(4-6*c)*vC c ∧ c*deriv hC c = 2*vC c-hC c := by
  have hk : 0 < K c := by unfold K; linarith
  rw [(vC_deriv hc hu).deriv, (hC_deriv hc hu).deriv]
  constructor <;> field_simp

theorem compact_continuous :
    ContinuousOn vC (Ioo 0 (1/2)) ∧ ContinuousOn hC (Ioo 0 (1/2)) :=
  ⟨fun _ h => (vC_deriv h.1 h.2).continuousAt.continuousWithinAt,
    fun _ h => (hC_deriv h.1 h.2).continuousAt.continuousWithinAt⟩

theorem chart_id (hq : 0 < q) :
    ξ (q/(1+q)) = 1/q ∧ K (q/(1+q)) = (1-q)/(1+q) := by
  unfold ξ K
  constructor <;> field_simp <;> ring

theorem vC_eq (hq : 0 < q) : vC (q/(1+q)) = Ve q := by
  unfold vC Ve
  rw [(chart_id hq).1, (chart_id hq).2]

theorem hC_eq (hq : 0 < q) : hC (q/(1+q)) = He q := by
  have hp : 0 < q/(1+q) := by positivity
  unfold hC He
  rw [← (chart_id hq).1, ← (chart_id hq).2, xi_square hp]
  field_simp

def vA := vC ∘ C
def hA := hC ∘ C

theorem C_range (ha : 1 < A) : 0 < C A ∧ C A < 1/2 := by
  have hh := H_pos ha
  have hv := V_pos ha
  constructor
  · exact mul_pos hh hv
  · unfold C H
    unfold H at hh
    linarith only [V_square ha, sq_pos_of_pos hh]

theorem C_eq (ha : 1 < A) : C A = (V A/A)/(1+V A/A) := by
  have hp := zero_lt_one.trans ha
  have hv := V_pos ha
  unfold C H
  field_simp
  linarith only [V_square ha]

theorem vA_eq (ha : 1 < A) : vA A = Ve (V A/A) := by
  unfold vA
  rw [Function.comp_apply, C_eq ha, vC_eq (div_pos (V_pos ha) (zero_lt_one.trans ha))]

theorem hA_eq (ha : 1 < A) : hA A = He (V A/A) := by
  unfold hA
  rw [Function.comp_apply, C_eq ha, hC_eq (div_pos (V_pos ha) (zero_lt_one.trans ha))]

/-- Supply the two exterior derivatives to the full projected chain rule. -/
theorem laws (ha : 1 < A) : Laws vA hA A := by
  obtain ⟨hc, hu⟩ := C_range ha
  exact Laws.of_compactness ha (vC_deriv hc hu) (hC_deriv hc hu)

theorem vA_continuous : ContinuousOn vA (Ioi 1) :=
  fun _ h => (laws h).dV.continuousAt.continuousWithinAt

theorem hA_continuous : ContinuousOn hA (Ioi 1) :=
  fun _ h => (laws h).dH.continuousAt.continuousWithinAt

theorem q_continuous : ContinuousOn Ve (Ioo 0 1) ∧ ContinuousOn He (Ioo 0 1) := by
  let f := fun q : ℝ => q/(1+q)
  have hc : ContinuousOn f (Ioo 0 1) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun _ hx => (add_pos one_pos hx.1).ne')
  have hm : MapsTo f (Ioo 0 1) (Ioo 0 (1/2)) := by
    intro x hx
    have hp := hx.1
    exact ⟨div_pos hp (by positivity), (div_lt_iff₀ (by positivity)).mpr
      (by linarith only [hx.2])⟩
  exact ⟨(compact_continuous.1.comp hc hm).congr (fun _ hx => (vC_eq hx.1).symm),
    (compact_continuous.2.comp hc hm).congr (fun _ hx => (hC_eq hx.1).symm)⟩

variable {t : ℝ}

theorem joint_chart (g : Region.Geometry A t (V A)) :
    (0 ≤ vA A ∧ vA A ≤ 6) ∧ (0 ≤ hA A ∧ hA A ≤ 15/4) := by
  rw [vA_eq g.low, hA_eq g.low]
  exact joint_bounds g

theorem unrestricted_chart (g : Region.Geometry A t (V A)) :
    (0 ≤ vA A ∧ vA A ≤ 229/40) ∧ (0 ≤ hA A ∧ hA A ≤ 3723/1000) := by
  rw [vA_eq g.low, hA_eq g.low]
  exact unrestricted_bounds g

theorem energy_chart (g : Region.Geometry A t (V A)) (hc : 104279*A^2 ≤ 499^2) :
    (0 ≤ vA A ∧ vA A ≤ 86/25) ∧ (0 ≤ hA A ∧ hA A ≤ 25/8) := by
  rw [vA_eq g.low, hA_eq g.low]
  exact energy_bounds g hc

/-! ## One-sided traces at the regular center -/

open Filter
open scoped Topology

private theorem first_term {a : ℕ → ℝ} {S : ℝ} (ha : Coeff a)
    (hs : HasSum (fun j : ℕ => (2-a j)*(q^2)^j) S) :
    2-a 0 ≤ S := by
  have hn (j : ℕ) : 0 ≤ (2-a j)*(q^2)^j := by
    have h : a j ≤ a 0 := antitone_nat_of_succ_le ha.dec (Nat.zero_le j)
    exact mul_nonneg (sub_nonneg.mpr (h.trans ha.first.le)) (by positivity)
  have he := hs.summable.sum_le_tsum (Finset.range 1) (fun j _ => hn j)
  rw [hs.tsum_eq] at he
  simpa using he

theorem Ve_center : Tendsto Ve (𝓝[>] 0) (𝓝 (4/5)) := by
  have hl : Tendsto (fun q : ℝ => 4/5*((1+q)^2*(1-q^2))) (𝓝[>] 0) (𝓝 (4/5)) := by
    have h : Continuous (fun q : ℝ => 4/5*((1+q)^2*(1-q^2))) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hu : Tendsto (fun q => vCap q 1) (𝓝[>] 0) (𝓝 (4/5)) := by
    have h : Continuous (fun q => vCap q 1) := by
      simp only [vCap, cap, Finset.sum_range_one]
      fun_prop
    have he := (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    rwa [show vCap 0 1 = 4/5 by norm_num [vCap, cap, aV]] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with q hq
    have he := first_term coeffV (exterior_series hq.1 hq.2).1
    have hh : 0 < 1-q^2 := by nlinarith only [hq.1, hq.2]
    have hp := hq.1
    rw [show 2-aV 0 = 4/5 by norm_num [aV]] at he
    exact (le_div_iff₀ (by positivity)).mp he
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with q hq
    exact (envelope hq.1 le_rfl hq.2 1).1.2

theorem He_center : Tendsto He (𝓝[>] 0) (𝓝 (8/5)) := by
  have hl : Tendsto (fun q : ℝ => 8/5*((1+q)*(1-q^2))) (𝓝[>] 0) (𝓝 (8/5)) := by
    have h : Continuous (fun q : ℝ => 8/5*((1+q)*(1-q^2))) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hu : Tendsto (fun q => hCap q 1) (𝓝[>] 0) (𝓝 (8/5)) := by
    have h : Continuous (fun q => hCap q 1) := by
      simp only [hCap, cap, Finset.sum_range_one]
      fun_prop
    have he := (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    rwa [show hCap 0 1 = 8/5 by norm_num [hCap, cap, aH]] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with q hq
    have he := first_term coeffH (exterior_series hq.1 hq.2).2
    have hh : 0 < 1-q^2 := by nlinarith only [hq.1, hq.2]
    have hp := hq.1
    rw [show 2-aH 0 = 8/5 by norm_num [aH]] at he
    exact (le_div_iff₀ (by positivity)).mp he
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with q hq
    exact (envelope hq.1 le_rfl hq.2 1).2.2

theorem q_center : Tendsto (fun A => V A/A) (𝓝[>] 1) (𝓝[>] 0) := by
  have hv : Continuous V := by unfold V; fun_prop
  have h := (hv.continuousAt (x := 1)).div continuousAt_id (by simp : id (1:ℝ) ≠ 0)
  have he : Tendsto (fun A => V A/A) (𝓝[>] 1) (𝓝 0) := by
    simpa [Pi.div_def, V] using h.continuousWithinAt.tendsto (s := Ioi 1)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨he, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_pos (V_pos hx) (zero_lt_one.trans hx)

theorem vA_center : Tendsto vA (𝓝[>] 1) (𝓝 (4/5)) := by
  apply (Ve_center.comp q_center).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (vA_eq hx).symm

theorem hA_center : Tendsto hA (𝓝[>] 1) (𝓝 (8/5)) := by
  apply (He_center.comp q_center).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (hA_eq hx).symm

end KerrGaps.Legendre
end
