import KerrGaps.UniformClock

/-!
# Weighted comparison without a cutoff at the center

A coefficient at most −1/5 absorbs the loss of 1/10 from the
twentieth-root weight. This gives one estimate valid for each star
on its entire radial interval, with the same constants.
-/

noncomputable section
namespace KerrGaps.Hartle.Star.Homogeneous

open Set Filter Sharp Sharp.Power
open scoped Topology

variable {s : Star} (h : s.Homogeneous) {x : ℝ} {e l u : ℝ → ℝ} {L K M : ℝ}
include h

theorem upper (hc : ContinuousOn e (Iic s.stop)) (hz : Tendsto e atBot (𝓝 L))
    (hd : ∀ y < s.stop, HasDerivWithinAt e
      ((l y*e y+u y)/s.path.A y) (Ici y) y)
    (hl : ∀ y < s.stop, l y ≤ -(1/5))
    (hu : ∀ y < s.stop, u y ≤ K*s.weight y)
    (hm : 0 < M) (hm' : 10*K < M) (hp : L < M) (hx : x ≤ s.stop) :
    e x ≤ M*s.weight x := by
  let d := fun y => e y-M*s.weight y
  let r := fun y => (l y*e y+u y)/s.path.A y-
    M*((s.w y-2)*s.weight y/20/s.path.A y)
  have he := (hz.sub (h.weight_center.const_mul M)).eventually_lt_const
    (by linarith : L-M*1 < 0)
  obtain ⟨a,ha,ha'⟩ := ((eventually_le_atBot x).and he).exists
  have hc' : ContinuousOn d (Icc a x) :=
    (hc.sub (h.weight_cont.const_mul M)).mono (fun _ hy => hy.2.trans hx)
  have hd' (y : ℝ) (hy : y ∈ Ico a x) : HasDerivWithinAt d (r y) (Ici y) y :=
    (hd _ (hy.2.trans_le hx)).fun_sub ((h.weight_deriv (hy.2.trans_le hx)).const_mul M)
  apply sub_nonpos.mp
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => 0)
    (B' := fun _ => 0) hc' hd' ha'.le (fun z => hasDerivAt_const z 0)
    ?_ (right_mem_Icc.mpr ha)
  intro y hy heq
  have hy' := hy.2.trans_le hx
  have hw := h.weight_pos hy'.le
  have hv := (h.w_range hy'.le).1
  change r y < 0
  unfold r
  rw [← mul_div_assoc M,← sub_div]
  apply div_neg_of_neg_of_pos _ (h.flow.posA _ hy'.le)
  change e y-M*s.weight y = 0 at heq
  rw [sub_eq_zero.mp heq]
  linarith only [mul_le_mul_of_nonneg_right (hl _ hy') (mul_pos hm hw).le,hu _ hy',
    mul_lt_mul_of_pos_right hm' hw,mul_pos hm (mul_pos hv hw)]

theorem estimate (hc : ContinuousOn e (Iic s.stop)) (hz : Tendsto e atBot (𝓝 L))
    (hd : ∀ y < s.stop, HasDerivWithinAt e
      ((l y*e y+u y)/s.path.A y) (Ici y) y)
    (hl : ∀ y < s.stop, l y ≤ -(1/5))
    (hu : ∀ y < s.stop, |u y| ≤ K*s.weight y)
    (hm' : 10*K < M) (hp : |L| < M) (hx : x ≤ s.stop) :
    |e x| ≤ M*s.weight x := by
  have hm := (abs_nonneg L).trans_lt hp
  refine abs_le.mpr ⟨neg_le.mp ?_,h.upper hc hz hd hl
    (fun z hz' => (le_abs_self _).trans (hu z hz')) hm hm' ((le_abs_self _).trans_lt hp) hx⟩
  apply h.upper (e := fun z => -e z) (u := fun z => -u z) hc.neg hz.neg _ hl
    (fun z hz' => (neg_le_abs _).trans (hu z hz')) hm hm' ((neg_le_abs _).trans_lt hp) hx
  exact fun z hz' => (hd z hz').neg.congr_deriv (by ring)

theorem derivative_B (hx : x < s.stop) :
    HasDerivWithinAt (fun y => star.B (s.j y))
      ((2-(s.j x+2)*star.B (s.j x)-star.B (s.j x)^2)/s.path.A x) (Ici x) x := by
  have ha := Tube.interior (h.j_range hx.le)
  apply ((star.db _ ha).comp_hasDerivWithinAt x (h.dj hx)).congr_deriv
  rw [← star.eqB _ ha]
  ring

theorem b_rate (hx : x < s.stop) :
    HasDerivWithinAt (fun y => b s.path y-star.B (s.j y))
      ((-(s.j x+2+b s.path x+star.B (s.j x))*(b s.path x-star.B (s.j x))+
        3*s.w x*b s.path x)/s.path.A x) (Ici x) x := by
  apply ((db h.flow x hx).fun_sub (h.derivative_B hx)).congr_deriv
  rw [Coupling.bRate,w,j,Sharp.s]
  ring

theorem b_error (hx : x ≤ s.stop) :
    |b s.path x-star.B (s.j x)| ≤ 150*s.weight x := by
  have hl : ContinuousAt star.B 3 :=
    (profile_deriv b_major (A := 3) (by norm_num [Tube.coord])).continuousAt
  have hp : star.B 3 = star.B₀ := by
    change series bSeq (Tube.coord 3) = _
    rw [show Tube.coord 3=0 by norm_num [Tube.coord],at_zero]
    exact b_zero
  have hc : ContinuousOn (fun y => star.B (s.j y)) (Iic s.stop) :=
    fun y hy => (star.db _ (Tube.interior (h.j_range hy))).continuousAt.comp_continuousWithinAt
      (h.cont_j y hy)
  refine h.estimate (l := fun z => -(s.j z+2+b s.path z+star.B (s.j z)))
    (u := fun z => 3*s.w z*b s.path z) (K := 12) ((cont_b h.flow).sub hc)
    ((db_center h.flow).sub (hl.tendsto.comp h.past_j)) (fun _ hz => h.b_rate hz)
    ?_ ?_ (by norm_num) ?_ hx
  · intro y hy
    have hv : 0 < b s.path y := sub_pos.mpr (restrict h.flow hy.le).b_pos
    linarith only [hv,(h.j_range hy.le).1,(Tube.ref_b star (h.j_range hy.le)).1]
  · intro y hy
    have hv : 0 < b s.path y := sub_pos.mpr (restrict h.flow hy.le).b_pos
    have hw := (h.w_range hy.le).1
    have hb : b s.path y ≤ 2 := by
      unfold b
      linarith only [(restrict h.flow hy.le).W_basic,h.low hy.le]
    rw [abs_of_pos (by positivity)]
    linarith only [h.weight_lower hy.le,mul_le_mul_of_nonneg_left hb hw.le]
  · rw [hp,abs_lt]
    constructor <;> nlinarith only [star.pos,star.root]

theorem y_rate (hx : x < s.stop) :
    HasDerivWithinAt (fun y => s.path.Y y-4)
      ((-(1+s.path.Y x)*(s.path.Y x-4)+ -3*s.w x*s.path.Y x)/s.path.A x) (Ici x) x := by
  apply ((h.flow.dY x hx).sub_const 4).congr_deriv
  rw [h.ell hx,w,j]
  ring

theorem y_error (hx : x ≤ s.stop) : |s.path.Y x-4| ≤ 650*s.weight x := by
  refine h.estimate (l := fun z => -(1+s.path.Y z))
    (u := fun z => -3*s.w z*s.path.Y z) (K := 60) (h.flow.contY.sub continuousOn_const)
    (h.center_Y.sub_const 4) (fun _ hz => h.y_rate hz) ?_ ?_ (by norm_num) (by norm_num) hx
  · intro y hy
    linarith only [(restrict h.flow hy.le).Y_bound.1]
  intro y hy
  have hw := (h.w_range hy.le).1
  obtain ⟨hy₀,hy₁⟩ := (restrict h.flow hy.le).Y_bound
  rw [abs_of_neg (by exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hw) hy₀)]
  linarith only [h.weight_lower hy.le,mul_lt_mul_of_pos_left hy₁ hw]

end KerrGaps.Hartle.Star.Homogeneous
