import KerrGaps.StellarBounds
import KerrGaps.RigidityBridgeEndpoint

/-!
# Sequences normalized at an exterior crossing

A history may continue in vacuum. A fixed crossing is placed at time
zero and the readout is taken at any subsequent vacuum matching point.
Only the geometric restriction A ≤ 5/3 is needed on that final segment.
The observed spin limit puts the final level inside the certified
range eventually, without any estimate on its rate of convergence.
-/

noncomputable section
namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

/-- The evolution is in the normalized clock. The matter inequality is
E ≥ 0, and Mean is the nonincreasing interior mean density condition. -/
structure Normalized (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Prop where
  time : 0 ≤ r
  flow : Region.Flow p r
  cont : ContinuousOn q (Iic r)
  projected : Projected p q r
  center : Tendsto q atBot (𝓝 (2/3))
  core : ∀ᶠ x in atBot, p.t x < V (p.A x)
  pressure : ∀ x ≤ r, p.t x ≤ V (p.A x)
  mean : RatioBridge.Mean p r
  energy : ∀ x < r, ((p.A x)^2 - 1 - (p.t x)^2)/2 ≤ p.matter x
  low : ∀ x ∈ Icc 0 r, p.A x ≤ 5/3
  endpt : p.t r = V (p.A r)

namespace Normalized

variable {p : Region.Path} {q : ℝ → ℝ} {r : ℝ} (f : Normalized p q r)
include f

theorem history : History Power.star p q where
  flow := restrict f.flow f.time
  cont := f.cont.mono (Iic_subset_Iic.mpr f.time)
  projected x hx := f.projected x (hx.trans_le f.time)
  center := f.center
  core := f.core
  vacuum x hx := f.pressure x (hx.trans f.time)
  cap x hx := (RatioBridge.strict_cap f.flow f.mean x (hx.trans f.time)).le
  energy x hx := f.energy x (hx.trans_le f.time)
  bounded := Power.bounded

theorem trace : Trace p q vA hA r (Stellar.surface p q r) := Stellar.trace f.flow q f.endpt

theorem spin : 1 + matched p q r = (Stellar.surface p q r).Qbar := by
  have hd : PointData p r := ⟨f.flow, f.endpt.le, f.low r (right_mem_Icc.mpr f.time)⟩
  have hs := hd.coefficient.1
  have hh := f.trace.gap ((Stellar.surface p q r).Qbar - 1)
  rw [gap_matched hs,Matching.match_bare f.trace.adm,sub_self,mul_zero] at hh
  linarith only [(mul_eq_zero.mp hh).resolve_left hs.ne']

theorem data (h : (Stellar.surface p q r).Qbar ≤ 1 + 21243/1000000) :
    Data Power.star p q r :=
  ⟨f.history, f.time, f.flow, f.cont, f.projected, f.low,
    fun x hx => f.pressure x hx.2, by linarith only [f.spin,h]⟩

end Normalized

variable {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}

/-- The proof uses the interval estimate at the limiting uniform sphere.
The history estimate is derived from the observed convergence. -/
theorem eventual_data (f : ∀ᶠ n in atTop, Normalized (p n) (q n) (r n))
    (hs : Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Qbar)
      atTop (𝓝 Uniform.endpoint.Qbar)) :
    ∀ᶠ n in atTop, Data Power.star (p n) (q n) (r n) := by
  have hu : Uniform.endpoint.Qbar < 1 + 21243/1000000 := by
    linarith only [Uniform.spin.2]
  filter_upwards [f,hs.eventually_lt_const hu] with n hn h
  exact hn.data h.le

end KerrGaps.Rigidity.Bridge
