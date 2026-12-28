import KerrGaps.HartlePressure

/-!
# Propagating the dominant-energy barrier

On the last interval with P ≥ z the mass variable z increases.
If the endpoint is in the certified domain, the whole interval is.
This allows arbitrary exits and reentries into that domain.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Barrier

open Set Filter Pressure Pressure.Certificate
open scoped Topology

variable {s : Star} (h : s.Regular) (hd : s.Dominant) {a b : ℝ}
include h hd

theorem monotone_z (hb : b ≤ s.stop) (hp : ∀ x ∈ Icc a b, z s x ≤ pressure s x) :
    MonotoneOn (z s) (Icc a b) := by
  apply Rigidity.ordered (h.cz.mono (fun _ hx => hx.2.trans hb))
  intro x hx
  have hx' := hx.2.trans_le hb
  exact ⟨_,(h.phase _ hx').dipole.Dz.comp x (h.clock x hx') (h.maps x),
    mul_nonneg (sub_nonneg.mpr ((hp x (Ico_subset_Icc_self hx)).trans (hd x hx')))
      (speed h hx'.le).1.le⟩

theorem propagate (hab : a ≤ b) (hb : b ≤ s.stop) (ha : e s a ≤ 0)
    (hu : 4*z s b ≤ ub) (hp : ∀ x ∈ Icc a b, z s x ≤ pressure s x) : e s b ≤ 0 := by
  have hz := monotone_z h hd hb hp
  let w := fun x : ℝ => Real.exp (-2*x)
  have wp (x : ℝ) : 0 < w x := Real.exp_pos _
  have dw (x : ℝ) : HasDerivAt w (-2*w x) x := by
    apply (((hasDerivAt_id' x).const_mul (-2)).exp).congr_deriv
    dsimp only [w]
    ring
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (dw x).continuousAt
  have hc := (cont h).mono (show Icc a b ⊆ Iic s.stop from fun _ hx => hx.2.trans hb)
  refine nonpos_of_mul_nonpos_left (no_rise (e := fun x => e s x*w x)
    (d := fun x => d s x*w x+e s x*(-2*w x)) hab (hc.mul cw.continuousOn)
    (fun x hx => (deriv h (hx.2.trans_le hb)).mul (dw x).hasDerivWithinAt)
    ?_ (mul_nonpos_of_nonpos_of_nonneg ha (wp _).le)) (wp b)
  intro x hx he
  have hx' := hx.2.trans_le hb
  have hu' := (mul_le_mul_of_nonneg_left (hz (Ico_subset_Icc_self hx)
    (right_mem_Icc.mpr hab) hx.2.le) (by norm_num : (0:ℝ) ≤ 4)).trans hu
  have hpos : 0 < e s x := pos_of_mul_pos_left he (wp x).le
  have hr := decreases (h.compact x hx'.le).1 (h.compact x hx'.le).2 hu'
    (hd x hx') (sub_pos.mp hpos)
  obtain ⟨hs,hs'⟩ := speed h hx'.le
  have ht : d s x < 2*e s x := (mul_lt_mul_of_pos_right hr hs).trans_le
    (mul_le_of_le_one_right (show 0 ≤ 2*e s x by positivity) hs')
  linarith only [mul_lt_mul_of_pos_right ht (wp x)]

theorem pressure_law (hb : b ≤ s.stop) (hu : 4*z s b ≤ ub) : pressure s b ≤ curve (z s b) := by
  by_contra! hpos
  have hb' := above (h.compact b hb).1 hu
  have hp := hb'.trans hpos
  obtain ⟨a,ha,ha'⟩ := ((eventually_le_atBot b).and (near h hd)).exists
  have hh : ∃ t ≤ b, e s t ≤ 0 ∧ ∀ x ∈ Icc t b, z s x ≤ pressure s x := by
    by_cases h₀ : ∀ x ∈ Icc a b, z s x ≤ pressure s x
    · exact ⟨a,ha,ha',h₀⟩
    push Not at h₀
    obtain ⟨u,hu',hux⟩ := h₀
    let D := fun x => pressure s x-z s x
    let S := Icc a b ∩ D ⁻¹' (Iic 0)
    have hc : ContinuousOn D (Icc a b) := (h.cP.sub h.cz).mono fun _ hz => hz.2.trans hb
    have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨t,ht,hm⟩ := hs.exists_isMaxOn ⟨u,hu',sub_nonpos.mpr hux.le⟩ continuousOn_id
    have ht' : pressure s t ≤ z s t := sub_nonpos.mp ht.2
    have hd' : ∀ x ∈ Icc t b, z s x ≤ pressure s x := by
      intro x hx
      by_contra! hlt
      obtain ⟨v,hv,heq⟩ := intermediate_value_Icc hx.2
        (hc.mono (Icc_subset_Icc_left (ht.1.1.trans hx.1)))
        (show (0:ℝ) ∈ Icc (D x) (D b) from
          ⟨sub_nonpos.mpr hlt.le,sub_nonneg.mpr hp.le⟩)
      have hin : v ∈ S := ⟨⟨ht.1.1.trans (hx.1.trans hv.1),hv.2⟩,heq.le⟩
      have hv' : x < v := lt_of_le_of_ne hv.1 (by
        rintro rfl
        exact (sub_neg.mpr hlt).ne heq)
      exact (hx.1.trans_lt hv').not_ge (hm hin)
    have ht₀ := ht.1.2
    have hz := monotone_z h hd hb hd' (left_mem_Icc.mpr ht₀) (right_mem_Icc.mpr ht₀) ht₀
    have hu₀ := (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4)).trans hu
    exact ⟨t,ht₀,sub_nonpos.mpr (ht'.trans
      (above (h.compact t (ht₀.trans hb)).1 hu₀).le),hd'⟩
  obtain ⟨t,ht,ht',ht''⟩ := hh
  exact (sub_pos.mpr hpos).not_ge (propagate h hd ht hb ht' hu ht'')

end KerrGaps.Hartle.Star.Barrier
