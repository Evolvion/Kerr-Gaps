import KerrGaps.RigidityInputs
import KerrGaps.RigidityElectric
import KerrGaps.RigidityMagnetic

/-!
# Four responses at a minimizing spin sequence

The fixed reference geometry and its incoming slopes specify the
limiting values. The actual sequence supplies only the projected
equations, a common crossing, vacuum endpoints and convergence of
the spin quadrupole. All four rates, the local bounds and the
conversion to observables are consequences.
-/

noncomputable section
namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

theorem Normalized.tide {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} (f : Normalized p q r) :
    electric p r = (Stellar.surface p q r).Lambda := by
  have t := f.trace
  rw [Legendre.surface_Lambda t.adm t.hc (RatioBridge.basis_of_trace t)]
  unfold electric
  rw [t.A,t.T,surface_V t.adm t.hc]

/-- Fixed data of the incoming reference solution down to a common
exterior cut. The target values are read out at this cut. -/
structure Incoming (R i l a d : ℝ → ℝ) : Prop where
  cont : ContinuousOn R (Iic 0)
  range : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3
  rate : ∀ z < 0, HasDerivWithinAt R (drift (R z)) (Ici z) z
  dipole : (Law.axial 1 2).Solution R (fun z => control (R z)) i 2
  positive_i : ∃ β > 0, ∀ z ≤ 0, β ≤ i z
  electric : Law.electric.Solution R (fun z => control (R z)) l 36
  positive_l : ∃ β > 0, ∀ z ≤ 0, β ≤ l z
  static : Magnetic.Motion 1 R (fun z => control (R z)) a 0
  irrotational : Magnetic.Motion (-1) R (fun z => control (R z)) d 0

def inertiaAt (R i : ℝ → ℝ) := Matching.dipoleInertia (R 0) (i 0) (H (R 0))
def tidalAt (R l : ℝ → ℝ) := Ratio.tide (R 0) (V (R 0)) (Ratio.primitive (V (R 0))) (l 0)

variable {p : ℕ → Region.Path} {q bp bm : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
  {R i l a d : ℝ → ℝ}

/-- The two magnetostatic signs are retained. The observed electric
quantity is Λ itself, with no supplied matching or tail estimate. -/
theorem four_limits (fn : ∀ᶠ n in atTop, Normalized (p n) (q n) (r n))
    (hs : Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Qbar)
      atTop (𝓝 Uniform.endpoint.Qbar))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (hp : ∀ᶠ n in atTop, Magnetic.Motion 1 (p n).A (p n).t (bp n) (r n))
    (hm : ∀ᶠ n in atTop, Magnetic.Motion (-1) (p n).A (p n).t (bm n) (r n))
    (ref : Incoming R i l a d) (hi : 0 < inertiaAt R i) :
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Ibar) atTop (𝓝 (inertiaAt R i)) ∧
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Lambda) atTop (𝓝 (tidalAt R l)) ∧
    Tendsto (fun n => Magnetic.observed 1 (p n) (bp n) (r n))
      atTop (𝓝 (Magnetic.read 1 (R 0) (a 0))) ∧
    Tendsto (fun n => Magnetic.observed (-1) (p n) (bm n) (r n))
      atTop (𝓝 (Magnetic.read (-1) (R 0) (d 0))) := by
  have f := eventual_data fn hs
  obtain ⟨j,hj,hj'⟩ := (f.and hcross).exists
  have hR := (hj.past.flow.low 0 le_rfl).trans_eq hj'
  have g := vacuum_geometry hR
  let x := Magnetic.read 1 (R 0) (a 0)
  let y := Magnetic.read (-1) (R 0) (d 0)
  have rd : Readouts (fun n => segment (p n) (q n) (r n)) (fun n => (p n).A)
      (fun n => electric (p n)) (fun n => Magnetic.observed 1 (p n) (bp n))
      (fun n => Magnetic.observed (-1) (p n) (bm n)) R (V (R 0)) (H (R 0)) (C (R 0))
      (inertiaAt R i) (tidalAt R l) x y (Magnetic.basis (σ := 1) (Or.inl rfl) hR)
        (Magnetic.basis (σ := -1) (Or.inr rfl) hR) := by
    obtain ⟨β,hβ,hb⟩ := ref.positive_i
    obtain ⟨γ,hγ,hl⟩ := ref.positive_l
    obtain ⟨sp,sm⟩ := magnetic_crossings hR f hcross hp hm ref.range ref.static
      ref.irrotational (p₀ := x) (m₀ := y) rfl rfl
    refine ⟨g,?_,electric_crossing f hcross g ref.electric hγ hl rfl,sp,sm⟩
    refine ⟨2,β,(fun n => b (p n)),i,hβ,f.mono (fun _ hn => hn.past.dipole),
      ref.dipole,hb,?_,rfl⟩
    filter_upwards [hcross] with n hn
    change Matching.dipoleInertia (R 0) (b (p n) 0) (H (R 0)) = inertia (p n) 0
    rw [inertia,hn]
  let D := max (electricConstant (tidalAt R l) 1) (max (magneticConstant x 1) (magneticConstant y 1))
  have hD : 0 ≤ D := (electricConstant_pos _ _).le.trans (le_max_left _ _)
  have hL := electric_local (l := tidalAt R l) (a := 1) (D := D) f (le_max_left _ _)
  obtain ⟨hP,hM⟩ := magnetic_pair (a := 1) (D := D) (p₀ := x) (m₀ := y)
    f hp hm (le_max_right _ _)
  obtain ⟨v,hv,hc⟩ := margin
  obtain ⟨hi',hl',hp',hm'⟩ := responses hv hc f (fn.mono fun _ h => h.trace) hs
    hcross ref.cont ref.range ref.rate rd hi (by norm_num : (0:ℝ) < 1) hD hL hP hM
  exact ⟨hi',hl'.congr' (fn.mono fun _ h => h.tide),hp',hm'⟩

end KerrGaps.Rigidity.Bridge
