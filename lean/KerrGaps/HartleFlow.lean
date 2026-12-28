import KerrGaps.HartleCenter

/-!
# Obtaining the projected evolution from raw fields

The upper limit A < 3 is propagated from the regular center.
The pointwise density is recovered as path.matter − P. Hence
E ≤ 3z is sufficient for the class B ceiling and the spin rigidity
hypotheses, without a separate bound on the pressure gradient.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Regular

open Set Filter Sharp
open scoped Topology

variable {s : Star} (h : s.Regular) {x : ℝ}
include h

theorem maps (x : ℝ) : MapsTo s.u (Ici x) (Ici (s.u x)) :=
  fun _ hz => h.order hz

theorem dA (hx : x < s.stop) :
    HasDerivWithinAt s.path.A (Region.rateA (s.path.A x) (s.path.t x) / s.path.A x)
      (Ici x) x := by
  apply ((h.phase x hx).flow (h.clock x hx) (h.maps x)).1.congr_deriv
  unfold Region.rateA Axial.delta
  simp only [path,Function.comp_apply]
  ring

theorem dt (hx : x < s.stop) :
    HasDerivWithinAt s.path.t (s.path.ℓ x * s.path.t x / s.path.A x) (Ici x) x := by
  have p := h.phase x hx
  apply (p.Dt.comp x (h.clock x hx) (h.maps x)).congr_deriv
  have hh := h.hpos hx.le
  rw [p.g_eq]
  simp only [path,Function.comp_apply,Reduction.Fields.A]
  field_simp
  ring

/-- 3−A has a nonnegative source 2(t²−(A−1)²)/A. -/
theorem high (hx : x ≤ s.stop) : s.path.A x < 3 := by
  obtain ⟨y,hy,hy'⟩ := ((eventually_le_atBot x).and
    (h.center_A.eventually_lt_const (by norm_num : (1:ℝ) < 3))).exists
  let k := fun z => -(s.path.A z - 1)/s.path.A z
  let d := fun z => 2*(s.path.t z^2-(s.path.A z-1)^2)/s.path.A z
  have sub : Icc y x ⊆ Iic s.stop := fun _ hz => hz.2.trans hx
  have hc := h.A_cont.mono sub
  have hk : ContinuousOn k (Icc y x) :=
    (hc.sub continuousOn_const).neg.div hc
      (fun _ hz => (zero_lt_one.trans (h.low (sub hz))).ne')
  apply sub_pos.mp
  refine Comparison.positive (r := d) (continuousOn_const.sub hc) hk ?_ ?_ (sub_pos.mpr hy')
    (right_mem_Icc.mpr hy)
  · intro z hz
    apply ((h.dA (hz.2.trans_le hx)).const_sub 3).congr_deriv
    simp only [k,d,Region.rateA,Pi.sub_apply]
    ring
  · intro z hz
    have hz' := hz.2.le.trans hx
    have ha := h.low hz'
    exact div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (h.input hz') 2)))
      (zero_lt_one.trans ha).le

theorem projected : Projected s.path s.spin s.stop :=
  fun z hz => ((h.phase z hz).flow (h.clock z hz) (h.maps z)).2.2.2

theorem flow : Region.Flow s.path s.stop where
  ca := h.A_cont
  ct := h.t_cont
  cw := h.W_cont
  cT := h.T_cont
  low _ hx := h.low hx
  high _ hx := h.high hx
  input _ hx := h.input hx
  matter _ hx := (h.sources hx).2.symm ▸ add_nonneg (h.density _ hx) (h.nonneg hx.le)
  core := (eventually_lt_atBot s.stop).mono fun _ hx =>
    (add_pos_of_nonneg_of_pos (h.density _ hx) (h.pressure _ hx)).trans_eq (h.sources hx).2.symm
  control _ hx := (h.sources hx).1
  da _ hx := h.dA hx
  dt _ hx := h.dt hx
  dw z hz := ((h.phase z hz).flow (h.clock z hz) (h.maps z)).2.2.1
  dT z hz := ((h.phase z hz).flow (h.clock z hz) (h.maps z)).2.1
  centerA := h.center_A
  centert := h.center_t
  centerW := h.center_W
  centerY := h.center_Y

theorem motion : SpinBounds.Motion s.path s.spin s.stop := by
  refine SpinBounds.Motion.of_trace h.flow h.spin_cont h.projected h.centerB ?_ (fun _ hx => h.cap hx)
  filter_upwards with z
  exact congrArg (fun y => y^2 * s.f.B₂ (s.u z) + Projection.F (s.path.A z) (s.path.t z)
    (s.path.T z)) (add_sub_cancel_right (s.f.d.h (s.u z)) (s.path.t z)).symm

theorem mean (m : s.Ordered) : RatioBridge.Mean s.path s.stop := by
  intro z hz
  have eq : s.path.A z - s.path.t z = s.f.d.h (s.u z) := add_sub_cancel_right _ _
  rw [eq,h.hsquare hz.le,(h.sources hz).2]
  linarith only [m z hz,h.pressure_identity hz.le]

theorem model (m : s.Ordered) : Rigidity.Model s.path s.spin s.stop where
  toMotion := h.motion
  mean := h.mean m
  energy _ hz := by
    rw [(h.sources hz).2,← h.pressure_identity hz.le]
    linarith only [h.density _ hz]
  endpt := h.endpt

end KerrGaps.Hartle.Star.Regular
