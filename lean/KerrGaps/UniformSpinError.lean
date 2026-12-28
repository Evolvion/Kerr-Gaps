import KerrGaps.UniformForceBound

/-!
# Saturation estimate for the projected spin

The affine equation compares two rates at a common trial value of
the spin. The coefficient of the actual error is the stellar damping.
The source is controlled by the three preceding estimates alone.
-/

noncomputable section
namespace KerrGaps.Hartle.Star

open Set Filter Sharp Sharp.Power Saturation
open scoped Topology

def mismatch (s : Star) (x : ℝ) :=
  let q := star.Q (s.j x)
  Saturation.force (s.path.A x) (s.path.t x) (b s.path x) (s.path.Y x) q -
    Saturation.force (s.j x) ((s.j x+1)/2) (star.B (s.j x)) 4 q

def loss (s : Star) (x : ℝ) :=
  Region.damping (s.path.A x) (s.path.t x) (s.path.W x) (s.path.T x)

def factor : ℝ := 10^14+|2/3-star.Q 3|

namespace Homogeneous

theorem q_cont {a : ℝ} (ha : a ∈ Ioc (1:ℝ) 3) : ContinuousAt star.Q a :=
  (profile_deriv q_major (A := a) (by
    rw [abs_lt,Tube.coord]; constructor <;> linarith only [ha.1,ha.2])).continuousAt

theorem q_cap {a : ℝ} (ha : a ∈ Tube.domain) : |star.Q a| ≤ 14 := by
  obtain ⟨hl,hu⟩ := Tube.q_limits star ha
  have he := abs_le.mp (Tube.q_error star bounded ha)
  rw [Tube.qError] at he
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he.1,he.2,(Tube.coord_range ha).2]

theorem force_ref {a : ℝ} (ha : a ∈ Tube.domain) :
    Saturation.force a ((a+1)/2) (star.B a) 4 (star.Q a) =
      Spin.coreFlow a * star.Q' a := by
  have ht : 0 < (a+1)/2 := by linarith only [ha.1]
  have he : (a+1)^2/((a+1)/2)^2=4 := by
    have hu : 0 < a+1 := by linarith
    field_simp
    ring
  have hh := force_eq a ((a+1)/2) (star.B a) ((a+1)^2) (star.Q a) ht
  rw [he] at hh
  rw [hh,star.eqQ _ ha]
  ring

variable {s : Star} (h : s.Homogeneous) {x : ℝ}
include h

theorem control_le_A (hx : x ≤ s.stop) : s.path.t x ≤ s.path.A x :=
  le_add_of_nonneg_left (h.hpos hx).le

theorem forcing (hx : x ≤ s.stop) : |s.mismatch x| ≤ 10^12*s.weight x := by
  have hr := h.weight_pos hx
  have ha := h.j_range hx
  have hu := h.high hx
  have hl := h.low hx
  have he := h.weight_lower hx
  have hd := (h.w_range hx).1
  unfold mismatch
  apply force_close hr.le
  · refine ⟨by rw [abs_of_pos (zero_lt_one.trans hl)];exact hu.le,
      by rw [abs_of_pos (by linarith only [ha.1] : 0 < s.j x)];exact ha.2.le,?_⟩
    rw [abs_sub_comm,← w,abs_of_pos hd]
    linarith
  · have hh := h.tpos hx
    refine ⟨by rw [abs_of_pos hh]; linarith only [hu,h.control_le_A hx],
      by rw [abs_of_pos (by linarith only [ha.1] : 0 < (s.j x+1)/2)]; linarith only [ha.2],?_⟩
    rw [show s.path.t x-(s.j x+1)/2 = -s.w x by unfold w j;ring,
      abs_neg,abs_of_pos hd]
    linarith
  · have hv : 0 < b s.path x := sub_pos.mpr (restrict h.flow hx).b_pos
    obtain ⟨h₁,h₂⟩ := Tube.ref_b star ha
    refine ⟨?_,?_,h.b_error hx⟩
    · rw [abs_of_pos hv,b]
      linarith only [hl,(restrict h.flow hx).W_basic]
    rw [abs_of_pos (by linarith only [h₁] : 0 < star.B (s.j x))]
    linarith only [h₂]
  · have hy := (restrict h.flow hx).Y_bound
    exact ⟨by rw [abs_of_pos hy.1]; linarith only [hy.2],by norm_num,h.y_error hx⟩
  exact ⟨q_cap ha,q_cap ha,by rw [sub_self,abs_zero]; positivity⟩

theorem dQ (hx : x < s.stop) :
    HasDerivWithinAt (fun y => star.Q (s.j y)) (Saturation.force (s.j x)
      ((s.j x+1)/2) (star.B (s.j x)) 4 (star.Q (s.j x))/s.path.A x) (Ici x) x := by
  have ha := h.j_range hx.le
  apply ((profile_deriv q_major (valid (Tube.interior ha))).comp_hasDerivWithinAt x
    (h.dj hx)).congr_deriv
  rw [force_ref ha]
  change star.Q' (s.j x) * _ = _
  ring

theorem diff_rate (hx : x < s.stop) :
    HasDerivWithinAt (fun y => s.spin y-star.Q (s.j y))
      ((s.loss x*(s.spin x-star.Q (s.j x))+s.mismatch x)/s.path.A x) (Ici x) x := by
  apply ((h.projected x hx).fun_sub (h.dQ hx)).congr_deriv
  dsimp only [loss,mismatch,Region.Path.Y]
  rw [force_eq _ _ _ _ _ (h.tpos hx.le),Projection.source_eq]
  unfold Region.damping Projection.LQ b
  ring

theorem spin_error (hx : x ≤ s.stop) :
    |s.spin x-star.Q (s.j x)| ≤ factor*s.weight x := by
  have hc : ContinuousOn (fun y => star.Q (s.j y)) (Iic s.stop) :=
    fun _ hy => (q_cont (Ioo_subset_Ioc_self (Tube.interior (h.j_range hy)))).comp_continuousWithinAt
      (h.cont_j _ hy)
  have he := (q_cont (by constructor <;> norm_num : (3:ℝ) ∈ Ioc 1 3)).tendsto.comp h.past_j
  refine h.estimate (l := s.loss) (u := s.mismatch) (h.spin_cont.sub hc)
    (h.motion.center.sub he) (fun _ hz => h.diff_rate hz) ?_
    (fun _ hz => h.forcing hz.le) ?_ ?_ hx
  · intro y hy
    exact ((restrict h.flow hy.le).damping_uniform
      (fun z hz => (h.control_le_A (hz.trans hy).le))).2.le
  · unfold factor
    linarith only [abs_nonneg (2/3-star.Q 3)]
  · unfold factor
    linarith

end Homogeneous
end KerrGaps.Hartle.Star
