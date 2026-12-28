import KerrGaps.RatioBridgeCenter
import KerrGaps.LegendreMatching
import KerrGaps.LegendreDerivative

/-!
# One projected flow for the sharp ratio and spin comparisons

The map u ↦ R+log u identifies the surface with 1 and the regular
center with 0. The comparison star below uses the given dipole
and flux along this map, with the same uniform reference function
as the spin comparison.
-/

noncomputable section
namespace KerrGaps.RatioBridge

open Set Filter Sharp
open Legendre (vA hA)
open scoped Topology

variable {p : Region.Path} {R u : ℝ} (f : Region.Flow p R) (c : Reference)

section Rates

include f

theorem close_s :
    ContinuousOn (close R (s p) 2) (Icc 0 1) :=
  close_continuous (cont_s f) (by convert f.centerA.add_const 1 using 2 <;> first | rfl | norm_num)

theorem close_b :
    ContinuousOn (close R (b p) 2) (Icc 0 1) :=
  close_continuous (cont_b f) (db_center f)

theorem close_T :
    ContinuousOn (close R p.T 0) (Icc 0 1) :=
  close_continuous f.cT (T_center f)

theorem close_B :
    ContinuousOn (close R (fun x => c.B (p.A x)) (Bcenter c)) (Icc 0 1) :=
  close_continuous (cont_B f c) (B_limit f c)

omit f in
def scale (p : Region.Path) (R u : ℝ) : ℝ := 1/p.A (time R u)/u

theorem deriv_s (hu : u ∈ Ioc 0 1) :
    HasDerivWithinAt (close R (s p) 2)
      (scale p R u * Coupling.geom (close R (s p) 2 u) (p.t (time R u))) (Iic u) u := by
  let d := fun x => Region.rateA (p.A x) (p.t x)/p.A x
  have hc : ContinuousOn d (Iic R) :=
    (((f.ca.pow 2).sub continuousOn_const).sub ((f.ct.pow 2).const_mul 2)).div f.ca
      (fun x hx => (f.posA x hx).ne')
  have hd (x : ℝ) (hx : x < R) : HasDerivWithinAt (s p) (d x) (Ici x) x :=
    (f.da x hx).add_const 1
  apply (close_derivative (cont_s f) hc hd 2 hu).congr_deriv
  rw [close_pos R _ _ hu.1]
  unfold scale d Coupling.geom s Region.rateA
  ring

theorem deriv_b (hu : u ∈ Ioc 0 1) :
    HasDerivWithinAt (close R (b p) 2)
      (scale p R u * Coupling.bRate (close R (s p) 2 u) (p.t (time R u))
        (close R (b p) 2 u)) (Iic u) u := by
  let d := fun x => Coupling.bRate (s p x) (p.t x) (b p x)/p.A x
  have hb := cont_b f
  have hc : ContinuousOn d (Iic R) := by
    have hs := ((cont_s f).sub continuousOn_const).sub (f.ct.const_mul 4)
      (f := fun z => s p z - 1)
    exact ((continuousOn_const.add (hs.mul hb)).sub (hb.pow 2)).div f.ca
      (fun x hx => (f.posA x hx).ne')
  apply (close_derivative (cont_b f) hc (db f) 2 hu).congr_deriv
  rw [close_pos R _ _ hu.1, close_pos R _ _ hu.1]
  unfold d scale
  ring

theorem deriv_T (hu : u ∈ Ioc 0 1) :
    HasDerivWithinAt (close R p.T 0)
      (scale p R u * Coupling.tRate (close R (s p) 2 u) (p.t (time R u))
        (close R p.T 0 u)) (Iic u) u := by
  let d := fun x => Region.rateT (p.A x) (p.t x) (p.T x)/p.A x
  have hq := (f.cT.pow 2).div (f.ct.pow 2) (fun x hx => pow_ne_zero _ (f.post x hx).ne')
  have hc : ContinuousOn d (Iic R) :=
    ((((f.ct.pow 2).const_mul 4).add (f.ca.mul f.cT)).sub hq).div f.ca
      (fun x hx => (f.posA x hx).ne')
  apply (close_derivative f.cT hc f.dT 0 hu).congr_deriv
  rw [close_pos R _ _ hu.1, close_pos R _ _ hu.1]
  unfold scale d Coupling.tRate s Region.rateT
  ring

theorem deriv_B (hu : u ∈ Ioc 0 1) :
    HasDerivWithinAt (close R (fun x => c.B (p.A x)) (Bcenter c))
      (c.B' (p.A (time R u)) *
        (scale p R u * Coupling.geom (close R (s p) 2 u) (p.t (time R u)))) (Iic u) u := by
  have he (y : ℝ) (hy : 0 < y) : close R (s p) 2 y-1 = p.A (time R y) := by
    rw [close_pos R _ _ hy]
    exact add_sub_cancel_right _ _
  have hx : close R (s p) 2 u-1 ∈ Ioo (1:ℝ) 3 := by
    rw [he u hu.1]
    exact domain f _ (time_le R hu)
  have hd := (c.db _ hx).comp_hasDerivWithinAt u ((deriv_s f hu).sub_const 1)
  rw [he u hu.1] at hd
  apply hd.congr_of_eventuallyEq_of_mem _ (mem_Iic.mpr le_rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.1)] with y hy
  rw [close_pos R _ _ hy, Function.comp_apply, he y hy]

end Rates

section Star

/-- This is the strict ceiling of the regular Buchdahl class. -/
def Ceiling (p : Region.Path) (R : ℝ) : Prop := ∀ y ≤ R, p.t y < s p y/2

theorem Ceiling.weak (m : Ceiling p R) : ∀ y ≤ R, p.t y ≤ s p y/2 :=
  fun y hy => (m y hy).le

/-- Actual construction of the coupled comparison star, including the
reference derivative and the regular values at the compactified center. -/
def star (f : Region.Flow p R) (c : Reference) (m : Ceiling p R) : Coupling.Star 1 where
  s := close R (s p) 2
  b := close R (b p) 2
  T := close R p.T 0
  B := close R (fun x => c.B (p.A x)) (Bcenter c)
  B' u := c.B' (p.A (time R u))
  t u := p.t (time R u)
  scale := scale p R
  B₀ := c.B₀
  root_pos := c.pos
  root := c.root
  cs := close_s f
  cb := close_b f
  cT := close_T f
  cB := close_B f c
  s₀ := close_zero _ _ _
  b₀ := close_zero _ _ _
  T₀ := close_zero _ _ _
  init := by rw [close_zero]; exact Bcenter_bound c
  bounds u hu := by
    have hx := time_le R hu
    have ha := f.posA _ hx
    obtain ⟨hl, hh⟩ := s_bounds f _ hx
    rw [close_pos R _ _ hu.1, close_pos R _ _ hu.1]
    exact ⟨hl, hh, by unfold s; linarith only [f.input _ hx],
      m _ hx, f.T_pos _ hx, div_pos (div_pos one_pos ha) hu.1⟩
  reference u hu := by
    have hx := domain f _ (time_le R hu)
    rw [close_pos R _ _ hu.1, close_pos R _ _ hu.1]
    exact ⟨c.floor _ hx, c.decreasing _ hx, c.coupling_eq hx⟩
  ds _ hu := deriv_s f hu
  db _ hu := deriv_b f hu
  dT _ hu := deriv_T f hu
  dB _ hu := deriv_B f c hu

variable (m : Ceiling p R)

theorem A_eq (hu : 0 < u) : Ratio.Profile.A (star f c m) u = p.A (time R u) := by
  change close R (s p) 2 u-1 = _
  rw [close_pos R _ _ hu]
  exact add_sub_cancel_right _ _

theorem V_eq (hu : 0 < u) : Ratio.Profile.V (star f c m) u = V (p.A (time R u)) := by
  unfold Ratio.Profile.V V
  rw [A_eq f c m hu]

theorem join : Ratio.Profile.Join (star f c m) (c.B (5/3)) := by
  refine ⟨c.floor (5/3) (by constructor <;> norm_num), ?_⟩
  intro u hu he
  rw [A_eq f c m hu.1] at he
  change close R (fun x => c.B (p.A x)) (Bcenter c) u = _
  rw [close_pos R _ _ hu.1, he]

theorem regular (vac : ∀ x < R, p.t x < V (p.A x)) (endpt : p.t R = V (p.A R)) :
    Ratio.Profile.Regular (star f c m) := by
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · intro u hu
    rw [V_eq f c m hu.1]
    exact vac _ (time_lt R hu)
  · rw [V_eq f c m zero_lt_one]
    change p.t (time R 1) = _
    simpa [time] using endpt
  · apply ((normalized_center f).comp (time_center R)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [V_eq f c m hu]
    change _ = close R p.T 0 u / _
    rw [close_pos R _ _ hu]
    rfl

end Star

end KerrGaps.RatioBridge
end
