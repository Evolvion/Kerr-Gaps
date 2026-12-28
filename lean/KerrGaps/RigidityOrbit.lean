import KerrGaps.RigiditySphere
import KerrGaps.UniformReference

/-!
# The clock on the limiting uniform sphere

For w = (3−A)/4 the normalized time is fixed by
w³(1−w) = (2/81) exp(2τ). We invert the polynomial only on
[0,1/2], where the branch is unique. The physical core ends at w=1/3.
-/

noncomputable section
namespace KerrGaps.Rigidity.Orbit

open Set Filter Function Sharp
open scoped Topology

def clock (w : ℝ) : ℝ := w^3*(1-w)
def solve := invFunOn clock (Icc 0 (1/2))
def tick (x : ℝ) : ℝ := 2/81*Real.exp (2*x)
def w (x : ℝ) : ℝ := solve (tick x)
def A (x : ℝ) : ℝ := 3-4*w x

theorem clock_deriv (u : ℝ) : HasDerivAt clock (u^2*(3-4*u)) u := by
  apply (((hasDerivAt_id' u).pow 3).fun_mul ((hasDerivAt_id' u).const_sub 1)).congr_deriv
  norm_num
  ring

theorem clock_strict : StrictMonoOn clock (Icc 0 (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun u _ => (clock_deriv u).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro u hu
  rw [(clock_deriv u).deriv]
  exact mul_pos (pow_pos hu.1 2) (by linarith only [hu.2])

theorem solved {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/16)) :
    solve u ∈ Icc (0:ℝ) (1/2) ∧ clock (solve u) = u := by
  apply invFunOn_pos
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    (fun z _ => (clock_deriv z).continuousAt.continuousWithinAt)
  norm_num [clock]
  exact hu

theorem inverse_cont {u : ℝ} (hu : u ∈ Ioo (0:ℝ) (1/16)) : ContinuousAt solve u := by
  obtain ⟨hl,he⟩ := solved (Ioo_subset_Icc_self hu)
  have he' : ∀ᶠ z in 𝓝 u, z ∈ Icc (0:ℝ) (1/16) := Icc_mem_nhds hu.1 hu.2
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases h : 0 ≤ y
    · have h' : y ∈ Icc (0:ℝ) (1/2) := ⟨h,hy.le.trans hl.2⟩
      have hh := (clock_strict h' hl hy).trans_eq he
      filter_upwards [he',Ioi_mem_nhds hh] with z hz hz'
      exact (clock_strict.lt_iff_lt h' (solved hz).1).mp (lt_of_lt_of_eq hz' (solved hz).2.symm)
    · exact he'.mono fun _ hz => lt_of_not_ge h |>.trans_le (solved hz).1.1
  · intro y hy
    by_cases h : y ≤ 1/2
    · have h' : y ∈ Icc (0:ℝ) (1/2) := ⟨hl.1.trans hy.le,h⟩
      have hh := he.symm.trans_lt (clock_strict hl h' hy)
      filter_upwards [he',Iio_mem_nhds hh] with z hz hz'
      exact (clock_strict.lt_iff_lt (solved hz).1 h').mp ((solved hz).2.trans_lt hz')
    · exact he'.mono fun _ hz => (solved hz).1.2.trans_lt (lt_of_not_ge h)

variable {x : ℝ}

theorem tick_bounds (hx : x ≤ 0) : tick x ∈ Ioc (0:ℝ) (2/81) := by
  unfold tick
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (by linarith))⟩

theorem tick_interior (hx : x ≤ 0) : tick x ∈ Ioo (0:ℝ) (1/16) :=
  ⟨(tick_bounds hx).1, (tick_bounds hx).2.trans_lt (by norm_num)⟩

theorem equation (hx : x ≤ 0) : clock (w x) = tick x :=
  (solved (Ioo_subset_Icc_self (tick_interior hx))).2

theorem w_range (hx : x ≤ 0) : w x ∈ Ioc (0:ℝ) (1/3) := by
  have hw : w x ∈ Icc (0:ℝ) (1/2) := (solved (Ioo_subset_Icc_self (tick_interior hx))).1
  obtain ⟨h₁,h₂⟩ := tick_bounds hx
  rw [← equation hx] at h₁ h₂
  exact ⟨(clock_strict.lt_iff_lt (by norm_num : (0:ℝ) ∈ Icc 0 (1/2)) hw).mp
    (by simpa only [clock,zero_pow (by decide : 3 ≠ 0),zero_mul] using h₁),
    (clock_strict.le_iff_le hw (by norm_num : (1/3:ℝ) ∈ Icc 0 (1/2))).mp
      (h₂.trans_eq (by norm_num [clock]))⟩

theorem w_zero : w 0 = 1/3 := by
  apply clock_strict.injOn (solved (Ioo_subset_Icc_self (tick_interior le_rfl))).1 (by norm_num)
  change clock (w 0) = _
  rw [equation le_rfl]
  norm_num [tick,clock]

theorem w_deriv (hx : x ≤ 0) :
    HasDerivAt w (2*w x*(1-w x)/A x) x := by
  have hp := (w_range hx).1
  have ha : 0 < 3-4*w x := by linarith only [(w_range hx).2]
  have hi := tick_interior hx
  have hd : HasDerivAt solve (w x^2*(3-4*w x))⁻¹ (tick x) := by
    refine HasDerivAt.of_local_left_inverse (inverse_cont hi) (clock_deriv (w x)) (by positivity) ?_
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with z hz
    exact (solved hz).2
  have dt : HasDerivAt tick (2*tick x) x := by
    apply ((((hasDerivAt_id' x).const_mul 2).exp).const_mul (2/81)).congr_deriv
    unfold tick
    ring
  apply (hd.comp x dt).congr_deriv
  rw [← equation hx,clock,A]
  field_simp

theorem A_zero : A 0 = 5/3 := by rw [A,w_zero]; norm_num

theorem A_range (hx : x ≤ 0) : A x ∈ Ico (5/3:ℝ) 3 := by
  obtain ⟨a,b⟩ := w_range hx
  unfold A
  constructor <;> linarith only [a,b]

theorem inside (hx : x ≤ 0) : A x ∈ Ioo (1:ℝ) 3 :=
  ⟨lt_of_lt_of_le (by norm_num) (A_range hx).1, (A_range hx).2⟩

theorem A_deriv (hx : x ≤ 0) : HasDerivAt A (drift (A x)) x := by
  apply (((w_deriv hx).const_mul 4).const_sub 3).congr_deriv
  have hh : 0 < A x := zero_lt_one.trans (inside hx).1
  rw [drift,control_core (A_range hx).1]
  field_simp
  unfold A
  ring

theorem A_cont : ContinuousOn A (Iic 0) :=
  fun _ hx => (A_deriv hx).continuousAt.continuousWithinAt

theorem w_past : Tendsto w atBot (𝓝 0) := by
  have hr : Tendsto tick atBot (𝓝 0) := by
    unfold tick
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ) < 2))).const_mul (2/81)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [eventually_le_atBot 0] with x hx
    exact hy.trans (w_range hx).1
  · intro y hy
    let a := min y (1/3)
    have h : 0 < a := lt_min hy (by norm_num)
    have h₀ : a ≤ 1/3 := min_le_right _ _
    have h₁ : 0 < clock a := mul_pos (pow_pos h _) (by linarith)
    filter_upwards [eventually_le_atBot 0,hr.eventually_lt_const h₁] with x hx he
    have hu : w x ∈ Icc (0:ℝ) (1/2) :=
      ⟨(w_range hx).1.le,(w_range hx).2.trans (by norm_num)⟩
    exact lt_of_lt_of_le ((clock_strict.lt_iff_lt hu
      (show a ∈ Icc (0:ℝ) (1/2) from ⟨h.le,h₀.trans (by norm_num)⟩)).mp
      ((equation hx).trans_lt he)) (min_le_left _ _)

end KerrGaps.Rigidity.Orbit
