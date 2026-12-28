import KerrGaps.SharpExteriorLift
import KerrGaps.LegendreDerivative

/-!
# Continuity and central limits of the spin comparisons

The ratio T/(2HV²) stays bounded near the center. This suffices even
without identifying a separate limit for that ratio.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source Set Filter Legendre
open scoped Topology

private theorem zero_times {u v : ℝ → ℝ} {M : ℝ}
    (hu : Tendsto u atBot (𝓝 0)) (hn : ∀ᶠ x in atBot, 0 ≤ u x)
    (hv : ∀ᶠ x in atBot, 0 ≤ v x ∧ v x ≤ M) :
    Tendsto (fun x => u x*v x) atBot (𝓝 0) := by
  have hm : Tendsto (fun x => u x*M) atBot (𝓝 0) := by simpa using hu.mul_const M
  refine tendsto_const_nhds.squeeze' hm ?_ ?_
  · filter_upwards [hn, hv] with x hx h using mul_nonneg hx h.1
  · filter_upwards [hn, hv] with x hx h using mul_le_mul_of_nonneg_left h.2 hx

private theorem bare_center_form {A : ℝ} (ha : 1 < A) (W T v h δ : ℝ) :
    let d := (W-4*H A)^2
    let y := Y A T
    let m := v+y*h
    bare A W T v h δ = (2*A+T)*H A/3 + C A*y/3 +
      (d*y*(1+C A)-d+5*δ*(d*m)/(H A)^2/8)/36 := by
  have hv := V_pos ha
  have hh := H_pos ha
  have he : T/(6*V A) = C A*Y A T/3 := by
    unfold C Y
    field_simp
    ring
  dsimp only [bare, Projection.F]
  rw [he]
  unfold C Y H
  ring

variable {p : Region.Path} {q z : ℝ → ℝ} {r : ℝ} (f : Region.Flow p r)
  (hq : Tendsto q atBot (𝓝 (2/3))) (vac : ∀ x < r, p.t x < V (p.A x))

include f

theorem V_center : Tendsto (fun x => V (p.A x)) atBot (𝓝 0) := by
  simpa only [V, one_pow, sub_self, Real.sqrt_zero] using ((f.centerA.pow 2).sub_const 1).sqrt

theorem H_center : Tendsto (fun x => H (p.A x)) atBot (𝓝 1) := by
  simpa only [H, sub_zero] using f.centerA.sub (V_center f)

theorem C_center : Tendsto (fun x => C (p.A x)) atBot (𝓝 0) := by
  simpa only [C, mul_zero] using (H_center f).mul (V_center f)

theorem B_center : Tendsto (fun x => B (p.A x)) atBot (𝓝 0) := by
  have hd : (1:ℝ)+1 ≠ 0 := by norm_num
  have hl := (V_center f).div (f.centerA.add_const 1) hd
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [eventually_le_atBot r] with x hx
  have ha := f.low x hx
  have hv := V_pos ha
  change V (p.A x)/(p.A x+1) = (p.A x-1)/V (p.A x)
  apply (div_eq_div_iff (by linarith) hv.ne').mpr
  linarith only [V_square ha]

include vac

theorem bounded_y :
    ∀ᶠ x in atBot, 0 ≤ Y (p.A x) (p.T x) ∧ Y (p.A x) (p.T x) ≤ 10 := by
  filter_upwards [eventually_lt_atBot r,
    (H_center f).eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with x hx hh
  have h := H_pos (f.low x hx.le)
  have v := V_pos (f.low x hx.le)
  have t := f.post x hx.le
  have T := f.T_pos x hx.le
  have hy : p.T x/(p.t x)^2 < 10 := (restrict f hx.le).Y_bound.2
  unfold Y
  constructor
  · positivity
  apply (div_le_iff₀ (by positivity)).mpr
  have he := (div_lt_iff₀ (pow_pos t 2)).mp hy
  have hm := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ 2*H (p.A x) by linarith only [hh]) (sq_nonneg (V (p.A x)))
  linarith only [he, hm, pow_le_pow_left₀ t.le (vac x hx).le 2]

theorem bounded_exterior :
    ∀ᶠ x in atBot, 0 ≤ vA (p.A x)+Y (p.A x) (p.T x)*hA (p.A x) ∧
      vA (p.A x)+Y (p.A x) (p.T x)*hA (p.A x) ≤ 44 := by
  filter_upwards [eventually_lt_atBot r, bounded_y f vac] with x hx hy
  obtain ⟨hv,hh⟩ := joint_chart (chart f hx (vac x hx).le).geom
  exact ⟨add_nonneg hv.1 (mul_nonneg hy.1 hh.1),
    (add_le_add hv.2 (mul_le_mul hy.2 hh.2 hh.1 (by norm_num))).trans (by norm_num)⟩

theorem CY_center :
    Tendsto (fun x => C (p.A x)*Y (p.A x) (p.T x)) atBot (𝓝 0) := by
  refine zero_times (C_center f) ?_ (bounded_y f vac)
  filter_upwards [eventually_lt_atBot r] with x hx using (chart f hx (vac x hx).le).cp.le

theorem bare_center (δ : ℝ) :
    Tendsto (fun x => bare (p.A x) (p.W x) (p.T x) (vA (p.A x)) (hA (p.A x)) δ)
      atBot (𝓝 (2/3)) := by
  let d (x : ℝ) := (p.W x-4*H (p.A x))^2
  have hd : Tendsto d atBot (𝓝 0) := by
    simpa [d] using (f.centerW.sub ((H_center f).const_mul 4)).pow 2
  have hn : ∀ᶠ x in atBot, 0 ≤ d x := Eventually.of_forall (fun _ => sq_nonneg _)
  have hy := zero_times hd hn (bounded_y f vac)
  have hm := zero_times hd hn (bounded_exterior f vac)
  have h₀ := ((((f.centerA.const_mul 2).add (T_center f)).mul
    (H_center f)).div_const 3).add ((CY_center f vac).div_const 3)
  have h₁ := ((hy.mul ((C_center f).const_add 1)).sub hd).add
    (((hm.const_mul (5*δ)).div ((H_center f).pow 2) (by norm_num)).div_const 8)
  have h := h₀.add (h₁.div_const 36)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_le_atBot r] with x hx
  exact (bare_center_form (f.low x hx) _ _ _ _ δ).symm

theorem tide_center :
    Tendsto (fun x => tidePhysical (p.A x) (p.W x) (p.T x)) atBot (𝓝 0) := by
  have hc := C_center f
  have hz := (hc.mul ((hc.const_sub 1).const_mul 2)).sub
    (((H_center f).pow 2).mul (CY_center f vac))
  have h := (((f.centerW.sub (H_center f)).pow 2).mul hz).div_const 27
  norm_num at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only [tidePhysical, C, Y]
  ring

include hq

theorem center_gap (j : Level) (δ : ℝ) :
    Tendsto (gap j p q vA hA (fun _ => δ)) atBot (𝓝 0) := by
  cases j
  · have h := hq.sub ((bare_center f vac δ).add (tide_center f vac))
    rw [add_zero, sub_self] at h
    exact h
  · unfold gap
    simpa only [physical, add_zero, sub_self] using hq.sub (bare_center f vac δ)

theorem center_lifted :
    Tendsto (gap .bare p q vA hA (liftedLevel p)) atBot (𝓝 0) := by
  apply (center_gap f hq vac .bare (63/10000)).congr'
  filter_upwards [(B_center f).eventually_lt_const (show (0:ℝ) < 17/25 by norm_num)] with x hx
  unfold gap liftedLevel
  rw [(lift_low hx.le).1]

omit vac hq

theorem cont_V : ContinuousOn (fun x => V (p.A x)) (Iic r) :=
  ((f.ca.pow 2).sub continuousOn_const).sqrt

theorem cont_H : ContinuousOn (fun x => H (p.A x)) (Iic r) := f.ca.sub (cont_V f)

theorem cont_Y : ContinuousOn (fun x => Y (p.A x) (p.T x)) (Iic r) :=
  f.cT.div (((cont_H f).const_mul 2).mul ((cont_V f).pow 2)) (fun x hx =>
    (mul_pos (mul_pos (by norm_num) (H_pos (f.low x hx))) (pow_pos (V_pos (f.low x hx)) 2)).ne')

theorem cont_bare (hz : ContinuousOn z (Iic r)) :
    ContinuousOn (fun x => bare (p.A x) (p.W x) (p.T x)
      (vA (p.A x)) (hA (p.A x)) (z x)) (Iic r) := by
  have hm : MapsTo p.A (Iic r) (Ioi 1) := fun x hx => f.low x hx
  have hv := cont_V f
  have hh := cont_H f
  have hy := cont_Y f
  have hF : ContinuousOn (fun x => Projection.F (p.A x) (V (p.A x)) (p.T x)) (Iic r) :=
    ((((f.ca.const_mul 2).add f.cT).mul hh).div_const 3).add
      (f.cT.div (hv.const_mul 6) (fun x hx =>
        (mul_pos (by norm_num) (V_pos (f.low x hx))).ne'))
  have hM := ((vA_continuous.comp f.ca hm).add (hy.mul (hA_continuous.comp f.ca hm))).div
    (hh.pow 2) (fun x hx => (pow_pos (H_pos (f.low x hx)) 2).ne')
  exact hF.add ((((f.cw.sub (hh.const_mul 4)).pow 2).div_const 36).mul
    (((hy.mul (continuousOn_const.add (hh.mul hv))).sub continuousOn_const).add
      (((hz.const_mul 5).mul hM).div_const 8)))

theorem cont_tide : ContinuousOn (fun x => tidePhysical (p.A x) (p.W x) (p.T x)) (Iic r) := by
  have hh := cont_H f
  have hc := hh.mul (cont_V f)
  have ho : ContinuousOn (fun _ => (1 : ℝ)) (Iic r) := continuousOn_const
  have hz := hc.mul (((ho.sub hc).const_mul 2).sub ((hh.pow 2).mul (cont_Y f)))
  exact (((f.cw.sub hh).pow 2).mul hz).div_const 27

theorem cont_variable (hc : ContinuousOn q (Iic r)) (hz : ContinuousOn z (Iic r)) (j : Level) :
    ContinuousOn (gap j p q vA hA z) (Iic r) := by
  cases j
  · exact hc.sub ((cont_bare f hz).add (cont_tide f))
  · exact hc.sub ((cont_bare f hz).add continuousOn_const)

theorem cont_gap (hc : ContinuousOn q (Iic r)) (j : Level) (δ : ℝ) :
    ContinuousOn (gap j p q vA hA (fun _ => δ)) (Iic r) :=
  cont_variable f hc continuousOn_const j

theorem cont_lifted (hc : ContinuousOn q (Iic r)) :
    ContinuousOn (gap .bare p q vA hA (liftedLevel p)) (Iic r) := by
  have hb : ContinuousOn (fun x => B (p.A x)) (Iic r) :=
    (f.ca.sub continuousOn_const).div (cont_V f) (fun x hx => (V_pos (f.low x hx)).ne')
  apply cont_variable f hc
  intro x hx
  exact (lift_derivative _).continuousAt.comp_continuousWithinAt (hb x hx)

include vac hq in
theorem center_outer (δ : ℝ) :
    Tendsto (outerGap p q vA hA δ) atBot (𝓝 0) := by
  have h := hq.sub (bare_center f vac δ)
  rw [sub_self] at h
  exact h

/-- B₂→0 implies the projected regular-center value. -/
theorem projected_center {b₂ : ℝ → ℝ} (hb : Tendsto b₂ atBot (𝓝 0))
    (he : ∀ᶠ x in atBot, q x = (p.A x-p.t x)^2*b₂ x +
      Projection.F (p.A x) (p.t x) (p.T x)) : Tendsto q atBot (𝓝 (2/3)) := by
  have hh := f.centerA.sub f.centert
  have hF := ((((f.centerA.const_mul 2).add (T_center f)).mul hh).div_const 3).add
    ((f.centerY.mul f.centert).div_const 6)
  have hc := ((hh.pow 2).mul hb).add hF
  norm_num at hc
  apply hc.congr'
  filter_upwards [eventually_le_atBot r, he] with x hx h
  have ht := f.post x hx
  rw [h, Projection.F, Region.Path.Y]
  field_simp

end KerrGaps.Sharp.Exterior
