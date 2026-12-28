import KerrGaps.HartleBarrier

/-!
# Five percent spin gap from dominant energy

The continuous rate of A at a density step supplies its incoming
derivative. No incoming derivative of the density or location of the
largest A is prescribed. All quantities refer to a single background.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Regular

open Set Filter Pressure Pressure.Certificate
open scoped Topology

variable {s : Star} (h : s.Regular)
include h

theorem incoming_A {x : ℝ} (hx : x ≤ s.stop) :
    HasDerivWithinAt s.path.A (Region.rateA (s.path.A x) (s.path.t x) / s.path.A x)
      (Iic x) x := by
  refine RatioBridge.incoming (d := fun y => Region.rateA (s.path.A y) (s.path.t y) /
    s.path.A y) h.A_cont ?_ (fun _ hz => h.dA hz) hx
  exact (((h.A_cont.pow 2).sub continuousOn_const).sub ((h.t_cont.pow 2).const_mul 2)).div
    h.A_cont (fun _ hz => (zero_lt_one.trans (h.low hz)).ne')

theorem maximum_A (hd : s.Dominant) {x : ℝ} (hx : x ≤ s.stop) :
    s.path.A x < 499 / Real.sqrt 104279 := by
  obtain ⟨a,ha,hal⟩ := ((eventually_le_atBot x).and (h.center_A.eventually_lt_const
    (h.low (x := s.stop) le_rfl))).exists
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ha.trans hx))
    (h.A_cont.mono Icc_subset_Iic_self)
  have hy₀ : a < y := hy.1.lt_of_ne (by
    rintro rfl
    exact hal.not_ge (hm (right_mem_Icc.mpr (ha.trans hx))))
  have ha₀ := zero_lt_one.trans (h.low hy.2)
  have hl := Profile.left_sign ⟨hy₀,hy.2⟩ hm (h.incoming_A hy.2)
  have hl' := (le_div_iff₀ ha₀).mp hl
  have hp : 0 < s.f.d.P (s.u y) := by
    unfold Region.rateA at hl'
    linarith only [hl',h.pressure_identity hy.2,pow_pos (h.tpos hy.2) 2]
  have hy' := hy.2.lt_of_ne (by
    rintro rfl
    exact hp.ne' h.surface)
  have hr := Profile.right_sign ⟨hy₀,hy'⟩ hm (h.dA hy')
  have hz : Region.rateA (s.path.A y) (s.path.t y) = 0 := by
    linarith only [hl',(div_le_iff₀ ha₀).mp hr]
  have hh := h.hpos hy.2
  have hg : s.f.d.h (s.u y) * (s.path.t y / s.f.d.h (s.u y)) = s.path.t y :=
    mul_div_cancel₀ _ hh.ne'
  apply lt_of_le_of_lt (hm ⟨ha,hx⟩)
  refine maximum_A_bound (ψ := psi (4*s.f.d.z (s.u y))) (g := s.path.t y / s.f.d.h (s.u y))
    (h.compact _ hy.2).1 hh hp (h.hsquare hy.2) ?_ ?_ ?_ ?_
  · rw [← show (s.f.d.h (s.u y))^2 = Pressure.f (s.f.d.z (s.u y)) from h.hsquare hy.2,
      pow_two,mul_assoc,hg,h.product hy.2]
    rfl
  · rw [mul_add,mul_one,hg]
    rfl
  · rw [hg]
    exact hz
  · intro hu
    exact ⟨Barrier.pressure_law h hd hy.2 hu,
      (valid _ ⟨mul_nonneg (by norm_num) (h.compact _ hy.2).1.le,hu⟩).2.2.2⟩

/-- η, the electric flux and the forced quadrupole refer to the same
background as the energy inequality. A separate pressure profile and
a coordinate identification are unnecessary. -/
theorem dominant_energy (hd : s.Dominant) : 21/20 < s.surface.Qbar := by
  rw [← h.surface_eq]
  apply h.motion.pressure_cap (Stellar.trace h.flow s.spin h.endpt)
  intro x hx
  have hh := pow_le_pow_left₀ (zero_lt_one.trans (h.low hx)).le (h.maximum_A hd hx).le 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hh
  linarith only [hh]

end KerrGaps.Hartle.Star.Regular
