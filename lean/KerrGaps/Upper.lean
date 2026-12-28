import KerrGaps.Bounds
import KerrGaps.Inertia
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Upper envelope for the moment of inertia

The upper reference starts at the same value as the regular dipole.
A sign test on B − 2/B − (4 − 3A) gives strict decrease without
differentiating a square root at either endpoint.
-/

namespace KerrGaps.Upper

open Set Filter Axial Inertia
open scoped Topology

/-- The input is the bounded positive solution on the hollow-core orbit. -/
structure Curve (U : ℝ → ℝ) : Prop where
  cont : ContinuousOn U (Ico 1 3)
  init : U 1 = 2
  pos : ∀ A ∈ Ico (1 : ℝ) 3, 0 < U A
  ode : ∀ A ∈ Ioo (1 : ℝ) 3, HasDerivAt U (upperSlope A (U A)) A

variable {U A b t : ℝ → ℝ} {a R : ℝ}

theorem slope_negative (h : Curve U) (ha : a ∈ Ioo (1 : ℝ) 3) :
    upperSlope a (U a) < 0 := by
  let e := fun x => U (-x) - 2/U (-x) - 4 + 3*(-x)
  have hc : ContinuousOn e (Icc (-a) (-1)) := by
    have hm : MapsTo (fun x => -x) (Icc (-a) (-1)) (Ico (1 : ℝ) 3) :=
      fun x hx => ⟨by linarith only [hx.2], by linarith only [hx.1, ha.2]⟩
    have cu : ContinuousOn (fun x => U (-x)) (Icc (-a) (-1)) :=
      h.cont.comp continuous_id.neg.continuousOn hm
    exact ((cu.sub (continuousOn_const.div cu (fun x hx => (h.pos _ (hm hx)).ne'))).sub
      continuousOn_const).add (continuous_id.neg.continuousOn.const_mul 3)
  have hn : ∀ x ∈ Ico (-a) (-1), -x ∈ Ioo (1 : ℝ) 3 := by
    intro x hx
    constructor <;> linarith only [hx.1, hx.2, ha.2]
  let d := fun x => upperSlope (-x) (U (-x)) * (-1)
  let de := fun x => d x - (0*U (-x)-2*d x)/(U (-x))^2 + 3*(-1)
  have he : 0 < e (-a) := by
    refine Comparison.positive_before (e := e) (de := de) (neg_lt_neg ha.1) hc ?_ ?_ ?_
    · intro x hx
      have hp := h.pos _ (Ioo_subset_Ico_self (hn x hx))
      have hi := (hasDerivAt_id' x).fun_neg
      have hu : HasDerivAt (fun z => U (-z)) (d x) x := (h.ode _ (hn x hx)).comp x hi
      exact (((hu.fun_sub ((hasDerivAt_const x 2).fun_div hu hp.ne')).sub_const 4).fun_add
        (hi.const_mul 3)).hasDerivWithinAt
    · intro x hx hneg
      have hp := h.pos _ (Ioo_subset_Ico_self (hn x hx))
      have ht := hn x hx
      have hn' : 0 ≤ upperSlope (-x) (U (-x)) := by
        apply div_nonneg _ (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).le
        change U (-x) - 2/U (-x) - 4 + 3*(-x) ≤ 0 at hneg
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hneg hp.le,
          div_mul_cancel₀ (2 : ℝ) hp.ne']
      have hd : d x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn' (by norm_num)
      have hd' : 0 ≤ (0*U (-x)-2*d x)/(U (-x))^2 :=
        div_nonneg (by linarith only [hd]) (sq_nonneg _)
      unfold de
      linarith only [hd, hd']
    · unfold e
      rw [neg_neg, h.init]
      norm_num
  have hp := h.pos a (Ioo_subset_Ico_self ha)
  unfold e at he
  rw [neg_neg] at he
  apply div_neg_of_neg_of_pos _ (mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr ha.2))
  nlinarith only [mul_pos he hp, div_mul_cancel₀ (2 : ℝ) hp.ne']

theorem below_two (h : Curve U) (ha : a ∈ Ioo (1 : ℝ) 3) : U a < 2 := by
  have hm : StrictAntiOn U (Icc 1 a) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 a) (h.cont.mono (Icc_subset_Ico_right ha.2)) ?_
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo (1 : ℝ) 3 := ⟨hx.1, hx.2.trans ha.2⟩
    rw [(h.ode x hx').deriv]
    exact slope_negative h hx'
  rw [← h.init]
  exact hm (left_mem_Icc.mpr ha.1.le) (right_mem_Icc.mpr ha.1.le) ha.1

/-- Propagate from the vanishing center difference and compare at R. -/
theorem upper (h : Curve U) (f : Bounds.Flow 1 2 R A b t)
    (hA : ∀ x ≤ R, A x ∈ Ioo (1 : ℝ) 3) (ht : ∀ x < R, A x - 1 < t x)
    (cA : Tendsto A atBot (𝓝 1)) (cb : Tendsto b atBot (𝓝 2)) :
    b R < U (A R) ∧ U (A R) < 2 := by
  have hu : ContinuousOn (fun x => U (A x)) (Iic R) :=
    h.cont.comp f.contA (fun x hx => Ioo_subset_Ico_self (hA x hx))
  have cu : Tendsto (fun x => U (A x)) atBot (𝓝 2) := by
    have ht' : Tendsto A atBot (𝓝[Ico 1 3] 1) := tendsto_nhdsWithin_iff.mpr ⟨cA,
      (eventually_le_atBot R).mono (fun x hx => Ioo_subset_Ico_self (hA x hx))⟩
    rw [← h.init]
    exact (h.cont 1 (by norm_num)).tendsto.comp ht'
  let k := fun x => (A x - 4*t x - b x - U (A x)) / A x
  let r := fun x => -contact 1 2 (A x) (U (A x)) (upperSlope (A x) (U (A x))) (t x) / A x
  have hr (x : ℝ) (hx : x < R) : 0 < r x := by
    have ha := hA x hx.le
    exact div_pos (neg_pos.mpr (upper_contact_neg ha.1 ha.2 (h.pos _ (Ioo_subset_Ico_self ha))
      (slope_negative h ha) (ht x hx))) (f.posA x hx.le)
  have hk : ContinuousOn k (Iic R) :=
    (((f.contA.sub (f.contt.const_mul 4)).sub f.contb).sub hu).div f.contA
      (fun x hx => (f.posA x hx).ne')
  refine ⟨sub_pos.mp (Comparison.from_center (e := fun x => U (A x) - b x) (r := r) (hu.sub f.contb) hk ?_ ?_ ?_
    (fun x hx => (hr x hx).le)), below_two h (hA R le_rfl)⟩
  · intro x hx
    have du := (h.ode _ (hA x hx.le)).comp_hasDerivWithinAt x (f.dA x hx)
    apply (du.fun_sub (f.db x hx)).congr_deriv
    unfold k r
    linear_combination -gap_identity_div 1 2 (A x) (b x) (U (A x))
      (upperSlope (A x) (U (A x))) (t x)
  · simpa only [sub_self] using cu.sub cb
  · filter_upwards [eventually_lt_atBot R, cA.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
      cb.eventually_const_lt (show (1:ℝ) < 2 by norm_num),
      cu.eventually_const_lt (show (1:ℝ) < 2 by norm_num)] with x hx h₁ h₂ h₃
    exact ⟨div_nonpos_of_nonpos_of_nonneg (by linarith only [h₁, h₂, h₃, f.post x hx.le])
      (f.posA x hx.le).le, hr x hx⟩

/-- The ceiling and the elementary estimate in the same normalization.
The number H is the lapse of the matching sphere in vacuum. -/
theorem inertia_bound {H : ℝ} (h : Curve U) (f : Bounds.Flow 1 2 R A b t)
    (hA : ∀ x ≤ R, A x ∈ Ioo (1 : ℝ) 3) (ht : ∀ x < R, A x - 1 < t x)
    (cA : Tendsto A atBot (𝓝 1)) (cb : Tendsto b atBot (𝓝 2))
    (hl : 0 < H) (hu : H < 1) (hv : 2*A R*H = 1 + H^2) :
    scaled (A R) (b R) H < scaled (A R) (U (A R)) H ∧
    scaled (A R) (U (A R)) H < (1+3*H)/((1+H)*(1+2*H)) ∧
    (1+3*H)/((1+H)*(1+2*H)) < 1 := by
  obtain ⟨hb, hp⟩ := upper h f hA ht cA cb
  have hp' := f.posb R le_rfl
  exact ⟨scaled_strict_mono hl hu hv hp'.le hb, scaled_cap hl hu hv (hp'.trans hb) hp⟩

end KerrGaps.Upper
