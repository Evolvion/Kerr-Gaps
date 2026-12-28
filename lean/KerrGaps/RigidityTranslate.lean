import KerrGaps.RigidityCrossing

/-!
# Translating the logarithmic clock to the final join

Translation preserves the one-sided equations, both signs of magnetic
motion and all end values. The location of the join may depend on the
star and need not be bounded along a sequence.
-/

noncomputable section
namespace KerrGaps.Rigidity

open Set Filter Sharp
open scoped Topology

def shift (z : ℝ) (u : ℝ → ℝ) (x : ℝ) := u (x+z)
def shiftPath (z : ℝ) (p : Region.Path) : Region.Path :=
  ⟨shift z p.A, shift z p.t, shift z p.W, shift z p.T, shift z p.ℓ⟩

namespace Shift

variable {p : Region.Path} {q : ℝ → ℝ} {x r z d : ℝ}

theorem past (z : ℝ) : Tendsto (fun u => u+z) atBot atBot :=
  tendsto_atBot_add_const_right atBot z tendsto_id

theorem cont (h : ContinuousOn q (Iic r)) (z : ℝ) :
    ContinuousOn (shift z q) (Iic (r-z)) :=
  h.comp (continuousOn_id.add continuousOn_const) (fun x hx => show x+z ≤ r from le_sub_iff_add_le.mp hx)

theorem translated (h : HasDerivWithinAt q d (Ici (x+z)) (x+z)) :
    HasDerivWithinAt (shift z q) d (Ici x) x := by
  have hh : HasDerivWithinAt (fun u => u+z) (1:ℝ) (Ici x) x :=
    ((hasDerivAt_id' x).add_const z).hasDerivWithinAt
  exact (h.comp x hh (fun _ hx => add_le_add_left hx _)).congr_deriv (mul_one _)

theorem flow (g : Region.Flow p r) (z : ℝ) : Region.Flow (shiftPath z p) (r-z) where
  ca := cont g.ca z
  ct := cont g.ct z
  cw := cont g.cw z
  cT := cont g.cT z
  low _ hx := g.low _ (le_sub_iff_add_le.mp hx)
  high _ hx := g.high _ (le_sub_iff_add_le.mp hx)
  input _ hx := g.input _ (le_sub_iff_add_le.mp hx)
  matter _ hx := g.matter _ (lt_sub_iff_add_lt.mp hx)
  core := (past z).eventually g.core
  control _ hx := g.control _ (lt_sub_iff_add_lt.mp hx)
  da _ hx := translated (g.da _ (lt_sub_iff_add_lt.mp hx))
  dt _ hx := translated (g.dt _ (lt_sub_iff_add_lt.mp hx))
  dw _ hx := translated (g.dw _ (lt_sub_iff_add_lt.mp hx))
  dT _ hx := translated (g.dT _ (lt_sub_iff_add_lt.mp hx))
  centerA := g.centerA.comp (past z)
  centert := g.centert.comp (past z)
  centerW := g.centerW.comp (past z)
  centerY := g.centerY.comp (past z)

theorem magnetic {σ : ℝ} {b : ℝ → ℝ} (z : ℝ) (h : Magnetic.Motion σ p.A p.t b r) :
    Magnetic.Motion σ (shiftPath z p).A (shiftPath z p).t (shift z b) (r-z) :=
  ⟨cont h.cont z,fun _ hx => translated (h.deriv _ (lt_sub_iff_add_lt.mp hx)),
    (past z).eventually h.seed⟩

theorem normalized (m : Model p q r) (cut : Cut p r z) :
    Bridge.Normalized (shiftPath z p) (shift z q) (r-z) where
  time := sub_nonneg.mpr cut.time
  flow := flow m.flow z
  cont := cont m.continuous z
  projected _ hx := translated (m.projected _ (lt_sub_iff_add_lt.mp hx))
  center := m.center.comp (past z)
  core := (past z).eventually ((eventually_lt_atBot r).mono m.pressure)
  pressure x hx := by
    rcases (le_sub_iff_add_le.mp hx).eq_or_lt with h|h
    · change p.t (x+z) ≤ V (p.A (x+z))
      rw [h,m.endpt]
    · exact (m.pressure _ h).le
  mean _ hx := m.mean _ (lt_sub_iff_add_lt.mp hx)
  energy _ hx := m.energy _ (lt_sub_iff_add_lt.mp hx)
  low x hx := cut.low (x+z) ⟨by linarith only [hx.1],le_sub_iff_add_le.mp hx.2⟩
  endpt := by simp only [shiftPath,shift,sub_add_cancel,m.endpt]

theorem center (cut : Cut p r z) : (shiftPath z p).A 0 = Orbit.A 0 := by
  simp only [shiftPath,shift,zero_add,cut.at_join,Orbit.A_zero]

@[simp] theorem surface (z : ℝ) (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) :
    Stellar.surface (shiftPath z p) (shift z q) (r-z) = Stellar.surface p q r := by
  simp only [Stellar.surface,shiftPath,shift,sub_add_cancel]

@[simp] theorem observed (σ z : ℝ) (p : Region.Path) (b : ℝ → ℝ) (r : ℝ) :
    Magnetic.observed σ (shiftPath z p) (shift z b) (r-z) = Magnetic.observed σ p b r := by
  simp only [Magnetic.observed,shiftPath,shift,sub_add_cancel]

end Shift

theorem cuts {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (f : ∀ᶠ n in atTop, Model (p n) (q n) (r n))
    (hs : Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Qbar)
      atTop (𝓝 Uniform.endpoint.Qbar)) :
    ∃ z : ℕ → ℝ, ∀ᶠ n in atTop, Cut (p n) (r n) (z n) := by
  classical
  have he : ∀ᶠ n in atTop, ∃ t, Cut (p n) (r n) t := by
    filter_upwards [f,hs.eventually_lt_const below_threshold] with n hn hu
    exact hn.crossing hu.le
  refine ⟨fun n => if h : ∃ t, Cut (p n) (r n) t then h.choose else 0,?_⟩
  filter_upwards [he] with n h
  rw [dite_eq_left h]
  exact h.choose_spec

end KerrGaps.Rigidity
