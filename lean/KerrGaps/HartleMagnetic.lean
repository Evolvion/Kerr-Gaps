import KerrGaps.HartleRigidity

/-!
# Rigidity with the two magnetic perturbations of the same background

The magnetic data consist of a mode and its log-radius derivative.
The mass and pressure are those of the rotating model. Here rotation
is understood to the order used in the perturbation equations.
-/

noncomputable section
namespace KerrGaps.Hartle

open Set Filter Rigidity
open scoped Topology

structure Mode where
  H : ℝ → ℝ
  J : ℝ → ℝ

namespace Mode

variable (d : Mode) (s : Star) (σ : ℝ)

def fields : Reduction.Fields := ⟨s.f.d.z,s.f.d.P,d.H,d.J⟩
def slope := (d.fields s).b σ ∘ s.u
def observed := Magnetic.observed σ s.path (d.slope s σ) s.stop

structure Regular : Prop where
  phase : ∀ x < s.stop, Reduction.Phase (d.fields s) σ 6 (s.E (s.u x)) (Ici (s.u x)) (s.u x)
  surface : 0 < d.H (s.u s.stop)
  cH : ContinuousOn (d.H ∘ s.u) (Iic s.stop)
  cJ : ContinuousOn (d.J ∘ s.u) (Iic s.stop)
  center : Tendsto ((d.fields s).y ∘ s.u) atBot (𝓝 3)

variable {s d σ}

theorem Regular.slope_center (w : d.Regular s σ) (h : s.Regular) :
    Tendsto (d.slope s σ) atBot (𝓝 (2+σ)) := by
  have hm := (h.center_h.mul (w.center.add_const (2*σ))).sub
    (h.center_A.const_mul (1+σ))
  rw [show (1:ℝ)*(3+2*σ)-(1+σ)*1 = 2+σ by ring] at hm
  exact hm

theorem Regular.motion (w : d.Regular s σ) (h : s.Regular) (hs : Magnetic.State σ) :
    Magnetic.Motion σ s.path.A s.path.t (d.slope s σ) s.stop := by
  apply Magnetic.Motion.regular hs
  · have hy : ContinuousOn ((d.fields s).y ∘ s.u) (Iic s.stop) := by
      refine w.cJ.div w.cH ?_
      intro x hx
      rcases (mem_Iic.mp hx).eq_or_lt with rfl|a
      · exact w.surface.ne'
      exact (w.phase _ a).mode.ne'
    exact (h.h_cont.mul (hy.add continuousOn_const)).sub (continuousOn_const.mul h.A_cont)
  · intro x hx
    apply ((w.phase x hx).evolution (by rcases hs with rfl|rfl <;> norm_num)
      (h.clock x hx) (h.maps x)).2.congr_deriv
    rw [Law.axial_eq,Axial.rate]
    change (6-1+σ+((2*σ-1)*s.path.A x-4*σ*s.path.t x)*d.slope s σ x-
      (d.slope s σ x)^2)/s.path.A x = _
    norm_num
  · exact w.slope_center h

end Mode

/-- Starting with the regular Hartle equations and the two linear
axial modes, convergence of the spin quadrupole forces convergence of
all four other responses. -/
theorem responses {s : ℕ → Star} {d e : ℕ → Mode}
    (f : ∀ᶠ n in atTop, (s n).Regular ∧ (s n).Ordered)
    (hs : Tendsto (fun n => (s n).surface.Qbar) atTop (𝓝 Uniform.endpoint.Qbar))
    (hp : ∀ᶠ n in atTop, (d n).Regular (s n) 1)
    (hm : ∀ᶠ n in atTop, (e n).Regular (s n) (-1)) :
    Tendsto (fun n => (s n).surface.Ibar) atTop (𝓝 Uniform.endpoint.Ibar) ∧
    Tendsto (fun n => (s n).surface.Lambda) atTop (𝓝 Uniform.endpoint.Lambda) ∧
    Tendsto (fun n => (d n).observed (s n) 1) atTop (𝓝 Orbit.staticValue) ∧
    Tendsto (fun n => (e n).observed (s n) (-1)) atTop (𝓝 Orbit.irrotationalValue) := by
  obtain ⟨hi,hl,hb⟩ := observables (p := fun n => (s n).path) (q := fun n => (s n).spin)
    (r := fun n => (s n).stop) (bp := fun n => (d n).slope (s n) 1)
    (bm := fun n => (e n).slope (s n) (-1))
    (f.mono fun _ h => h.1.model h.2) (spin_limit f hs)
    ((f.and hp).mono fun _ h => h.2.motion h.1.1 (.inl rfl))
    ((f.and hm).mono fun _ h => h.2.motion h.1.1 (.inr rfl))
  exact ⟨hi.congr' (f.mono fun _ h => congrArg Matching.Surface.Ibar h.1.surface_eq),
    hl.congr' (f.mono fun _ h => congrArg Matching.Surface.Lambda h.1.surface_eq),hb⟩

end KerrGaps.Hartle
