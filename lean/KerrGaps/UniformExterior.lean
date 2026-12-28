import KerrGaps.UniformChannel
import KerrGaps.RigidityOrbitResponse

/-!
# Joining the uniform comparison to its vacuum field

The two slopes solve the same equation at the join. This is what
permits the comparison on a trajectory that crosses it repeatedly.
-/

noncomputable section
namespace KerrGaps.Uniform.Channel

open Set Filter Sharp Sharp.Exterior Rigidity
open scoped Topology

variable {c : Channel} {L : ℝ → ℝ} {a : ℝ}

structure Exterior (c : Channel) (L : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Ioc (1:ℝ) (5/3), 0 < L x
  law : ∀ x ∈ Ioc (1:ℝ) (5/3), HasDerivAt L (contactRate c.σ c.n x (L x) (V x)) x
  join : L (5/3) = c.core (5/3)

def joined (c : Channel) (L : ℝ → ℝ) (x : ℝ) := if x ≤ 5/3 then L x else c.core x

def slope (c : Channel) (L : ℝ → ℝ) (x : ℝ) :=
  contactRate c.σ c.n x (c.joined L x) (Rigidity.control x)

theorem left (c : Channel) (L : ℝ → ℝ) (ha : a ≤ 5/3) : c.joined L a = L a := ite_eq_left ha

theorem outer_input (hl : 1 < a) (hu : a ≤ 5/3) : control a = V a := by
  apply min_eq_left
  change V a ≤ _
  nlinarith only [hl,V_pos hl,V_square hl,
    mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ a+1)]

theorem active (ha : a ∈ Ioo (1:ℝ) 3) : 0 < control a ∧ 0 < Axial.delta a (control a) := by
  rcases le_total a (5/3) with hu|hu
  · rw [outer_input ha.1 hu]
    exact ⟨V_pos ha.1,(Ceiling.vacuum_delta (V_pos ha.1) (V_square ha.1)).2⟩
  rw [control_core hu]
  exact ⟨by linarith only [ha.1],(Ceiling.uniform_delta ha.1 ha.2).2⟩

namespace Exterior

variable (r : c.Exterior L)
include r

theorem right (ha : 5/3 ≤ a) : c.joined L a = c.core a := by
  rcases ha.eq_or_lt with he|he
  · rw [← he,left c L le_rfl,r.join]
  exact ite_eq_right he.not_ge

theorem positive (ha : a ∈ Ioo (1:ℝ) 3) : 0 < c.joined L a := by
  rcases le_total a (5/3) with hu|hu
  · rw [left c L hu]
    exact r.pos a ⟨ha.1,hu⟩
  rw [r.right hu]
  exact c.core_pos (Ioo_subset_Ioc_self ha)

theorem derivative (ha : a ∈ Ioo (1:ℝ) 3) :
    HasDerivAt (c.joined L) (c.slope L a) a := by
  have dl (hl : a ≤ 5/3) : HasDerivAt L (c.slope L a) a := by
    rw [slope,left c L hl,outer_input ha.1 hl]
    exact r.law _ ⟨ha.1,hl⟩
  have dr (hr : 5/3 ≤ a) : HasDerivAt c.core (c.slope L a) a := by
    rw [slope,r.right hr,control_core hr]
    exact c.core_deriv ha
  rcases lt_trichotomy a (5/3) with h|h|h
  · exact (dl h.le).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun _ hz => left _ _ hz.le)
  · apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := a)]
    exact ((dl h.le).hasDerivWithinAt.congr (fun _ hx => left _ _ (le_trans hx h.le))
      (left _ _ h.le)).union ((dr h.ge).hasDerivWithinAt.congr
        (fun _ hx => r.right (le_trans h.ge hx)) (r.right h.ge))
  exact (dr h.le).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun _ hz => r.right hz.le)

theorem outer_test (hl : 1 < a) (hu : a < 5/3) :
    0 < Axial.H c.σ c.n a (L a) (V a) := by
  have hh (x : ℝ) (hx : x ∈ Icc a (5/3)) : x ∈ Ioc (1:ℝ) (5/3) :=
    ⟨hl.trans_le hx.1,hx.2⟩
  have hs : ContinuousOn V (Icc a (5/3)) :=
    fun x hx => (V_deriv (hh x hx).1).continuousAt.continuousWithinAt
  have hb : ContinuousOn L (Icc a (5/3)) :=
    fun x hx => (r.law x (hh x hx)).continuousAt.continuousWithinAt
  have he : 0 < Axial.H c.σ c.n (5/3) (L (5/3)) (V (5/3)) := by
    rw [r.join,Orbit.at_join.1,show (4:ℝ)/3 = (5/3+1)/2 by norm_num]
    exact c.core_test (by constructor <;> norm_num)
  refine Ceiling.H_pos (B := L) (s := V)
    (dB := fun x => contactRate c.σ c.n x (L x) (V x)) (ds := fun x => x/V x)
    hu (by norm_num) c.pos c.allowed he.le ?_ ?_ ?_ ?_ ?_
  · have h₀ := continuousOn_const.div hb (f := fun _ => c.n) (fun x hx => (r.pos x (hh x hx)).ne')
    exact ((((h₀.sub hb).add (continuousOn_id.const_mul (2*c.σ-1))).const_mul c.σ).sub
      (hs.const_mul 2)).sub (((continuousOn_id.pow 2).sub continuousOn_const).div hs
      (fun x hx => (V_pos (hh x hx).1).ne'))
  · intro x hx
    have hu' := hh x (Ico_subset_Icc_self hx)
    exact ⟨r.pos x hu',r.law _ hu'⟩
  · intro x hx
    have h := hl.trans_le hx.1
    exact ⟨V_pos h,sub_pos.mp (H_pos h), (div_pos (zero_lt_one.trans h) (V_pos h)).le,V_deriv h⟩
  · exact fun _ hx => (Ceiling.vacuum_delta (V_pos (hl.trans_le hx.1)) (V_square
      (hl.trans_le hx.1))).2
  · exact fun _ hx => contact_zero (Ceiling.vacuum_delta (V_pos (hl.trans_le hx.1))
      (V_square (hl.trans_le hx.1))).2

theorem sign (ha : a ∈ Ioo (1:ℝ) 3) :
    0 < Axial.H c.σ c.n a (c.joined L a) (control a) := by
  rcases lt_or_ge a (5/3) with hu|hu
  · rw [left c L hu.le,outer_input ha.1 hu.le]
    exact r.outer_test ha.1 hu
  rw [r.right hu,control_core hu]
  exact c.core_test ha

end Exterior
end KerrGaps.Uniform.Channel
