import KerrGaps.UniformReference
import KerrGaps.UniformAxial
import KerrGaps.Bounds
import KerrGaps.Ceiling

/-!
# Uniform reference for axial responses

A single Riccati law covers the rotation dipole and the two magnetic
quadrupoles. The sign of the first variation is derived on the
uniform segment, including the singular initial point at A = 3.
-/

noncomputable section
namespace KerrGaps.Uniform

open Set Filter Sharp Sharp.Power
open scoped Topology

structure Channel where
  σ : ℝ
  n : ℝ
  m : Power.Mode
  allowed : σ = 1 ∨ (σ = -1 ∧ 4 ≤ n)
  μ : m.μ = 3+2*σ
  root : m.α^2 + m.μ*m.α = n
  major : Major m.coeff 2

def rotation : Channel where
  σ := 1
  n := 2
  m := Power.dipole
  allowed := Or.inl rfl
  μ := by norm_num [Power.dipole]
  root := root_sq
  major := fun n => (b_major n).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

def static : Channel where
  σ := 1
  n := 6
  m := Mode.static
  allowed := Or.inl rfl
  μ := by norm_num [Mode.static]
  root := Mode.static_eq
  major := Mode.static_major

def irrotational : Channel where
  σ := -1
  n := 4
  m := Mode.irrotational
  allowed := Or.inr ⟨rfl,le_rfl⟩
  μ := by norm_num [Mode.irrotational]
  root := Mode.irrotational_eq
  major := Mode.irrotational_major

def contactRate (σ n A b s : ℝ) := -Axial.rate σ n A b s / Axial.delta A s

theorem contact_zero {σ n A b s : ℝ} (hd : 0 < Axial.delta A s) :
    Axial.contact σ n A b (contactRate σ n A b s) s = 0 := by
  rw [Axial.contact,contactRate,mul_div_cancel₀ _ hd.ne',add_neg_cancel,mul_zero]

namespace Channel

variable (c : Channel)

theorem sq : c.σ^2 = 1 := by
  rcases c.allowed with h|⟨h,_⟩ <;> norm_num [h]

theorem pos : 0 < c.n := by
  have ha := c.m.pos
  have hμ : 0 < c.m.μ := zero_lt_one.trans_le c.m.slope
  rw [← c.root]
  positivity

def core := profile c.m.coeff

theorem lower {x : ℝ} (hl : 0 ≤ x) (hu : x < 1/2) : c.m.α ≤ series c.m.coeff x := by
  apply floor_test (F' := Power.slope c.m.coeff) hl hu (by rw [at_zero,c.m.zero])
    (fun _ hx => (c.major.regular hx).1)
  intro t ht hv he
  have hp := c.m.pos
  rcases ht.eq_or_lt with h|h
  · have hm := zero_lt_one.trans_le c.m.slope
    rw [← h,slope_zero,c.m.succ 0,c.m.zero]
    simp only [inner,Finset.range_zero,Finset.sum_empty,sub_zero,Nat.cast_zero]
    positivity
  have hh := c.m.equation c.root c.major (x := t) (by rwa [abs_of_pos h])
  rw [he] at hh
  have hf : 0 < 1-t := by linarith
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*t*(1-t))
  linarith only [hh,c.root,mul_pos hp h]

theorem core_pos {A : ℝ} (ha : A ∈ Ioc (1:ℝ) 3) : 0 < c.core A :=
  c.m.pos.trans_le (c.lower (by rw [Tube.coord]; linarith only [ha.2])
    (by rw [Tube.coord]; linarith only [ha.1]))

theorem core_cont {A : ℝ} (ha : A ∈ Ioc (1:ℝ) 3) : ContinuousAt c.core A :=
  (profile_deriv c.major (by
    rw [abs_lt,Tube.coord]; constructor <;> linarith only [ha.1,ha.2])).continuousAt

theorem initial : c.core 3 = c.m.α := by
  rw [core,profile,show Tube.coord 3 = 0 by norm_num [Tube.coord],at_zero,c.m.zero]

theorem core_deriv {A : ℝ} (ha : A ∈ Ioo (1:ℝ) 3) :
    HasDerivAt c.core (contactRate c.σ c.n A (c.core A) ((A+1)/2)) A := by
  apply (profile_deriv c.major (Power.valid ha)).congr_deriv
  have hd := Ceiling.uniform_delta ha.1 ha.2
  have he := c.m.equation c.root c.major (Power.valid ha)
  rw [contactRate, eq_div_iff hd.2.ne',mul_comm, hd.1,
    show (3-A)*(A+1)/2 = -Spin.coreFlow A by unfold Spin.coreFlow; ring,
    neg_mul,scale_rate,he,c.μ]
  unfold Axial.rate core profile Tube.coord
  ring

theorem core_test {A : ℝ} (ha : A ∈ Ioo (1:ℝ) 3) :
    0 < Axial.H c.σ c.n A (c.core A) ((A+1)/2) := by
  let s := fun x : ℝ => (x+1)/2
  have hh (x : ℝ) (hx : x ∈ Icc A 3) : x ∈ Ioc (1:ℝ) 3 := ⟨ha.1.trans_le hx.1,hx.2⟩
  have hs : ContinuousOn s (Icc A 3) := (continuousOn_id.add continuousOn_const).div_const _
  have hb : ContinuousOn c.core (Icc A 3) := fun x hx => (c.core_cont (hh x hx)).continuousWithinAt
  have he : Axial.H c.σ c.n 3 (c.core 3) (s 3) = 0 := by
    rw [c.initial,show s 3 = 2 by norm_num [s]]
    exact Ceiling.inner_H c.sq c.m.pos (by rw [← c.μ,c.root])
  refine Ceiling.H_pos (B := c.core) (s := s)
    (dB := fun x => contactRate c.σ c.n x (c.core x) (s x)) (ds := fun _ => 1/2)
    ha.2 le_rfl c.pos c.allowed he.ge ?_ ?_ ?_ ?_ ?_
  · have h₀ := continuousOn_const.div hb (f := fun _ => c.n)
      (fun x hx => (c.core_pos (hh x hx)).ne')
    exact ((((h₀.sub hb).add (continuousOn_id.const_mul (2*c.σ-1))).const_mul c.σ).sub
      (hs.const_mul 2)).sub (((continuousOn_id.pow 2).sub continuousOn_const).div hs
      (fun x hx => (show 0 < s x by unfold s; linarith only [hx.1,ha.1]).ne'))
  · intro x hx
    exact ⟨c.core_pos (hh x (Ico_subset_Icc_self hx)),c.core_deriv ⟨ha.1.trans_le hx.1,hx.2⟩⟩
  · intro x hx
    exact ⟨by unfold s; linarith only [hx.1,ha.1],by unfold s; linarith only [hx.1,ha.1],
      by norm_num,((hasDerivAt_id' x).add_const 1).div_const 2⟩
  · exact fun _ hx => (Ceiling.uniform_delta (ha.1.trans_le hx.1) hx.2).2
  · exact fun _ hx => contact_zero (Ceiling.uniform_delta (ha.1.trans_le hx.1) hx.2).2

end Channel
end KerrGaps.Uniform
