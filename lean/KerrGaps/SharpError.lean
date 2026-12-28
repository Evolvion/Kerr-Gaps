import KerrGaps.Comparison
import KerrGaps.Spin

/-!
# Error transport from the singular endpoint

A bounded solution cannot have positive weighted excess at any interior
point. Such an excess would increase to the right, whereas the weight
3−A forces its upper bound to vanish. Differentiability within the whole
interval excludes jumps.
-/

namespace KerrGaps.Sharp

open Set Filter
open scoped Topology

private theorem weighted_rate {x D d k ε : ℝ} (hx : x ∈ Ico (5/3 : ℝ) 3)
    (he : 0 < ε) (hk : 3 ≤ k)
    (hr : Spin.coreFlow x*d+k*D ≤ 2*ε*((3-x)/4))
    (hf : 0 < (3-x)*(D-ε*((3-x)/4))) :
    0 < -1*(D-ε*((3-x)/4)) + (3-x)*(d-ε*(-1/4)) := by
  have hw := sub_pos.mpr hx.2
  have hg := pos_of_mul_pos_right hf hw.le
  have hD : 0 < D := (show 0 < ε*((3-x)/4) by positivity).trans (sub_pos.mp hg)
  have ha : 0 < (x+1)/2 := by linarith only [hx.1]
  have h : D-ε*((3-x)/4) < (3-x)*d := by
    by_contra! h
    unfold Spin.coreFlow at hr
    linarith only [hr, mul_le_mul_of_nonneg_left h ha.le,
      mul_le_mul_of_nonneg_right (show (x+1)/2 ≤ 2 by linarith only [hx.2]) hg.le,
      mul_le_mul_of_nonneg_right hk hD.le, hD]
  linarith only [h, mul_pos he hw]

private theorem singular_upper (D D' : ℝ → ℝ) (ε M : ℝ) (he : 0 < ε)
    (bound : ∀ x ∈ Ico (5/3 : ℝ) 3, D x ≤ M)
    (der : ∀ x ∈ Ico (5/3 : ℝ) 3, HasDerivWithinAt D (D' x) (Ici (5/3)) x)
    (res : ∀ x ∈ Ico (5/3 : ℝ) 3, ∃ k : ℝ, 3 ≤ k ∧
        Spin.coreFlow x*D' x+k*D x ≤ 2*ε*((3-x)/4))
    {A : ℝ} (hA : A ∈ Ico (5/3 : ℝ) 3) : D A ≤ ε*((3-A)/4) := by
  let w (x : ℝ) := 3-x
  let F (x : ℝ) := w x * (D x-ε*(w x/4))
  let F' (x : ℝ) := -1*(D x-ε*(w x/4)) + w x*(D' x-ε*(-1/4))
  have cont : ContinuousOn D (Ico (5/3 : ℝ) 3) :=
    fun x hx => (der x hx).continuousWithinAt.mono Ico_subset_Ici_self
  have cw : ContinuousOn w (Ico (5/3 : ℝ) 3) := continuousOn_const.sub continuousOn_id
  have cf : ContinuousOn F (Ico (5/3 : ℝ) 3) :=
    cw.mul (cont.sub ((cw.div_const 4).const_mul ε))
  have df (x : ℝ) (hx : x ∈ Ico (5/3 : ℝ) 3) :
      HasDerivWithinAt F (F' x) (Ici x) x := by
    have dw : HasDerivWithinAt w (-1) (Ici x) x :=
      ((hasDerivAt_id' x).const_sub 3).hasDerivWithinAt
    have hd := (der x hx).mono (Ici_subset_Ici.mpr hx.1)
    exact dw.fun_mul (hd.fun_sub ((dw.div_const 4).const_mul ε))
  by_contra! h
  have hF : 0 < F A := mul_pos (sub_pos.mpr hA.2) (sub_pos.mpr h)
  have lim : Tendsto (fun x : ℝ => (3-x)*M) (𝓝[<] (3 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[<] (3 : ℝ)) (𝓝 3) := nhdsWithin_le_nhds
    simpa using (hid.const_sub 3).mul_const M
  obtain ⟨b,hb,hbF⟩ := ((show ∀ᶠ b in 𝓝[<] (3 : ℝ), b ∈ Ioo A 3 from
    Ioo_mem_nhdsLT hA.2).and (lim.eventually_lt_const hF)).exists
  have sub : Icc A b ⊆ Ico (5/3 : ℝ) 3 :=
    fun _ hy => ⟨hA.1.trans hy.1, hy.2.trans_lt hb.2⟩
  have cmp (x : ℝ) (hx : x ∈ Ico A b) (heq : -F x = -F A) : -F' x < 0 := by
    have hy := sub (Ico_subset_Icc_self hx)
    obtain ⟨k,hk,hr⟩ := res x hy
    have hf : 0 < F x := by rwa [neg_inj.mp heq]
    exact neg_neg_of_pos (weighted_rate hy he hk hr hf)
  have hcmp : -F b ≤ -F A :=
    image_le_of_deriv_right_lt_deriv_boundary (f' := fun x => -F' x)
      (B := fun _ => -F A) (B' := fun _ => 0)
      (cf.mono sub).neg (fun x hx => (df x (sub (Ico_subset_Icc_self hx))).neg)
      le_rfl (fun x => hasDerivAt_const x (-F A)) cmp (right_mem_Icc.mpr hb.1.le)
  have hw : 0 < w b := sub_pos.mpr hb.2
  have hup : F b ≤ (3-b)*M := mul_le_mul_of_nonneg_left
    ((sub_le_self (D b) (by positivity : 0 ≤ ε*(w b/4))).trans
      (bound b (sub (right_mem_Icc.mpr hb.1.le)))) hw.le
  exact hbF.not_ge ((neg_le_neg_iff.mp hcmp).trans hup)

/-- A residual linear in the distance from the singular endpoint gives
an error of the same order. No continuity of the coefficient k is needed. -/
theorem singular_error (D D' : ℝ → ℝ) (ε : ℝ) (he : 0 < ε)
    (bounded : ∃ M : ℝ, ∀ A ∈ Ico (5/3 : ℝ) 3, |D A| ≤ M)
    (der : ∀ A ∈ Ico (5/3 : ℝ) 3, HasDerivWithinAt D (D' A) (Ici (5/3)) A)
    (res : ∀ A ∈ Ico (5/3 : ℝ) 3, ∃ k : ℝ, 3 ≤ k ∧
      |Spin.coreFlow A * D' A + k * D A| ≤ 2 * ε * ((3-A)/4))
    {A : ℝ} (hA : A ∈ Ico (5/3 : ℝ) 3) : |D A| ≤ ε * ((3-A)/4) := by
  obtain ⟨M, hM⟩ := bounded
  rw [abs_le]
  constructor
  · apply neg_le.mp
    refine singular_upper (fun x => -D x) (fun x => -D' x) ε M he
      (fun x hx => (neg_le_abs _).trans (hM x hx)) (fun x hx => (der x hx).neg) ?_ hA
    intro x hx
    obtain ⟨k,hk,hr⟩ := res x hx
    exact ⟨k,hk,by linarith only [(abs_le.mp hr).1]⟩
  · refine singular_upper D D' ε M he (fun x hx => (le_abs_self _).trans (hM x hx)) der ?_ hA
    intro x hx
    obtain ⟨k,hk,hr⟩ := res x hx
    exact ⟨k,hk,(abs_le.mp hr).2⟩

end KerrGaps.Sharp
