import KerrGaps.HartleTable

/-!
# Mean density in the normalized radial clock

We use z/r², which differs from the mean energy density by a positive
constant. The right derivative suffices even at a finite density jump.
-/

noncomputable section
namespace KerrGaps.Hartle.Star

open Set Filter

def meanDensity (s : Star) (x : ℝ) := s.f.d.z (s.u x) / s.f.r (s.u x)^2

/-- Uniform density on each shell, with the surface value taken from
the interior. The perturbations obey the same equations as before. -/
structure Homogeneous (s : Star) : Prop extends Regular s where
  matter : ∀ x < s.stop, s.E (s.u x) = 3*s.f.d.z (s.u x)

variable {s : Star} {x : ℝ}

namespace Regular

variable (h : s.Regular)
include h

theorem mean_cont : ContinuousOn s.meanDensity (Iic s.stop) :=
  h.cz.div (h.cr.pow 2) (fun _ hx => (pow_pos (h.signs hx).2.2.1 2).ne')

theorem mean_deriv (hx : x < s.stop) : HasDerivWithinAt s.meanDensity
    ((s.E (s.u x)-3*s.f.d.z (s.u x)) * s.f.d.h (s.u x) /
      (s.path.A x*s.f.r (s.u x)^2)) (Ici x) x := by
  have p := h.phase x hx
  have hr := p.radius
  have ha := zero_lt_one.trans (h.low hx.le)
  have hz := p.dipole.Dz.comp x (h.clock x hx) (h.maps x)
  have dr := p.Dr.comp x (h.clock x hx) (h.maps x)
  apply (hz.fun_div (dr.fun_pow 2) (pow_pos hr 2).ne').congr_deriv
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  change 0 < s.f.d.A (s.u x) at ha
  change _ = _ / (s.f.d.A (s.u x)*s.f.r (s.u x)^2)
  field_simp
  ring

theorem mean_order : s.Ordered ↔ AntitoneOn s.meanDensity (Iic s.stop) := by
  constructor
  · intro hm x hx y hy hxy
    have hc : ContinuousOn (-s.meanDensity) (Icc x y) :=
      h.mean_cont.neg.mono (fun _ hz => hz.2.trans hy)
    have hu : MonotoneOn (-s.meanDensity) (Icc x y) := by
      refine Rigidity.ordered hc ?_
      intro z hz
      have hz' := hz.2.trans_le hy
      exact ⟨_,(h.mean_deriv hz').neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm z hz')) (h.hpos hz'.le).le)
        (mul_nonneg (h.flow.posA _ hz'.le).le (sq_nonneg _)))⟩
    exact neg_le_neg_iff.mp (hu (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy)
  intro hm x hx
  have hs : Icc x s.stop ⊆ Iic s.stop := Icc_subset_Iic_self
  have hd := (h.mean_deriv hx).mono (Icc_subset_Ici_self (a := s.stop))
  have he := (hd.derivWithin (uniqueDiffOn_Icc hx x (left_mem_Icc.mpr hx.le))).symm
  have hn := he.trans_le (hm.mono hs).derivWithin_nonpos
  by_contra! hgt
  exact hn.not_gt (div_pos (mul_pos (sub_pos.mpr hgt) (h.hpos hx.le))
    (mul_pos (h.flow.posA _ hx.le) (pow_pos (h.signs hx.le).2.2.1 2)))

theorem homogeneous_iff : s.Homogeneous ↔
    ∀ x ≤ s.stop, s.meanDensity x = s.meanDensity s.stop := by
  constructor
  · intro u x hx
    have hm := h.mean_order.mp (fun _ hz => (u.matter _ hz).le)
    refine le_antisymm ?_ (hm hx (mem_Iic.mpr le_rfl) hx)
    refine Rigidity.ordered (h.mean_cont.mono Icc_subset_Iic_self) ?_
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
    intro y hy
    exact ⟨_,h.mean_deriv hy.2,by rw [u.matter _ hy.2,sub_self,zero_mul,zero_div]⟩
  intro he
  refine ⟨h,?_⟩
  intro x hx
  have hu := uniqueDiffOn_Icc hx x (left_mem_Icc.mpr hx.le)
  have hd := ((h.mean_deriv hx).mono Icc_subset_Ici_self).derivWithin hu
  have hz := (((hasDerivAt_const x (s.meanDensity s.stop)).hasDerivWithinAt.congr
    (fun y (hy : y ∈ Icc x s.stop) => he y hy.2) (he x hx.le)).derivWithin hu)
  have hr := (div_eq_zero_iff.mp (hd.symm.trans hz)).resolve_right
    (mul_pos (h.flow.posA x hx.le) (pow_pos (h.signs hx.le).2.2.1 2)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (h.hpos hx.le).ne')

end Regular

theorem Homogeneous.ordered (u : s.Homogeneous) : s.Ordered :=
  fun _ hz => (u.matter _ hz).le

end KerrGaps.Hartle.Star
