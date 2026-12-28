import KerrGaps.HartleHistory

/-!
# Continuity of the projections and their central data

The normalized electric flux Y is evaluated after canceling the
positive t². All limits at the center are obtained before dividing
by a quantity tending to zero.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Regular

open Set Filter Sharp
open scoped Topology
variable {s : Star} (h : s.Regular)
include h

theorem h_cont : ContinuousOn (s.f.d.h ∘ s.u) (Iic s.stop) :=
  (continuousOn_const.sub (h.cz.const_mul 2)).sqrt

theorem t_cont : ContinuousOn s.path.t (Iic s.stop) :=
  (h.cz.add h.cP).div h.h_cont (fun _ hx => (h.hpos hx).ne')

theorem A_cont : ContinuousOn s.path.A (Iic s.stop) := h.h_cont.add h.t_cont

theorem W_cont : ContinuousOn s.path.W (Iic s.stop) := by
  have he : ContinuousOn (s.f.η ∘ s.u) (Iic s.stop) :=
    (h.cJ.div h.cH (fun _ hx => (h.signs hx).1.ne')).sub continuousOn_const
  exact h.h_cont.mul (continuousOn_const.add he)

theorem U_cont : ContinuousOn (s.f.U ∘ s.u) (Iic s.stop) :=
  h.cve.div h.che (fun _ hx => (h.signs hx).2.1.ne')

theorem T_cont : ContinuousOn s.path.T (Iic s.stop) := by
  have he : ContinuousOn (s.f.t₂ ∘ s.u) (Iic s.stop) :=
    h.U_cont.neg.div (h.cz.add h.cP) (fun _ hx => (h.active hx).ne')
  exact ((h.h_cont.const_mul 2).mul (h.t_cont.pow 2)).mul he

theorem B_cont : ContinuousOn (s.f.B₂ ∘ s.u) (Iic s.stop) := by
  have hn : ContinuousOn (s.f.N ∘ s.u) (Iic s.stop) :=
    ((h.cj.mul h.cH).div h.cr (fun _ hx => (h.signs hx).2.2.1.ne')).pow 2
  exact (h.cv₂.sub (h.U_cont.mul h.ch₂)).div hn (fun _ hx => (h.N_pos hx).ne')

theorem spin_cont : ContinuousOn s.spin (Iic s.stop) := by
  have h₁ := ((h.A_cont.const_mul 2).add h.T_cont).mul (h.A_cont.sub h.t_cont)
  have h₂ := h.T_cont.div (h.t_cont.const_mul 6) (fun _ hx =>
    (mul_pos (by norm_num : (0:ℝ) < 6) (h.tpos hx)).ne')
  exact ((h.h_cont.pow 2).mul h.B_cont).add ((h₁.div_const 3).add h₂)

theorem center_h : Tendsto (s.f.d.h ∘ s.u) atBot (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub (h.centerZ.const_mul 2)).sqrt
  rw [mul_zero,sub_zero,Real.sqrt_one] at hh
  exact hh

theorem center_t : Tendsto s.path.t atBot (𝓝 0) := by
  have ht := (h.centerZ.add h.centerP).div h.center_h one_ne_zero
  rw [zero_add,zero_div] at ht
  exact ht

theorem center_A : Tendsto s.path.A atBot (𝓝 1) := by
  have ha := h.center_h.add h.center_t
  rw [add_zero] at ha
  exact ha

theorem center_W : Tendsto s.path.W atBot (𝓝 4) := by
  have hw := h.center_h.mul ((tendsto_const_nhds (x := (4:ℝ))).add h.centerη)
  rw [add_zero,one_mul] at hw
  exact hw

theorem center_Y : Tendsto s.path.Y atBot (𝓝 1) := by
  have he := (h.center_h.const_mul 2).mul h.centerT
  rw [show (2:ℝ)*1*(1/2)=1 by norm_num] at he
  apply he.congr'
  filter_upwards [eventually_le_atBot s.stop] with x hx
  change 2*s.f.d.h (s.u x)*s.f.t₂ (s.u x) =
    2*s.f.d.h (s.u x)*s.path.t x^2*s.f.t₂ (s.u x)/s.path.t x^2
  have hp := h.tpos hx
  field_simp

end KerrGaps.Hartle.Star.Regular
