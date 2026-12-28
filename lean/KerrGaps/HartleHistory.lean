import KerrGaps.RigidityTheorem
import KerrGaps.Projection

/-!
# From one-sided TOV and Hartle equations to the comparison domain

All raw fields use log radius as argument. The map u sends normalized
time τ to log radius. Its derivative is h/A, as obtained from a local
inverse in Reduction.Phase.inverse_clock. Only the outgoing equations
are used at interfaces. Continuity of the matched fields is required,
while the density E is allowed to jump.
-/

noncomputable section
namespace KerrGaps.Hartle

open Set Filter Sharp
open scoped Topology

structure Star where
  f : Projection.Fields
  E : ℝ → ℝ
  u : ℝ → ℝ
  stop : ℝ

namespace Star

variable (s : Star)

def path : Region.Path where
  A := s.f.d.A ∘ s.u
  t := s.f.d.t ∘ s.u
  W := s.f.W ∘ s.u
  T := s.f.T ∘ s.u
  ℓ x := s.f.d.h (s.u x) * s.f.qp (s.E (s.u x)) (s.u x) - s.f.d.A (s.u x)

def spin := s.f.Qp ∘ s.u
def obs := Stellar.surface s.path s.spin s.stop

/-- Raw inputs to the rotational bounds. No bound on A or any of
the responses, and no sign of a comparison residual, is imposed. -/
structure Regular : Prop where
  order : Monotone s.u
  clock : ∀ x < s.stop, HasDerivWithinAt s.u
    (s.f.d.h (s.u x) / s.f.d.A (s.u x)) (Ici x) x
  phase : ∀ x < s.stop, Projection.Hartle s.f (s.E (s.u x)) (Ici (s.u x)) (s.u x)
  compact : ∀ x ≤ s.stop, 0 < s.f.d.z (s.u x) ∧ 0 < 1-2*s.f.d.z (s.u x)
  pressure : ∀ x < s.stop, 0 < s.f.d.P (s.u x)
  density : ∀ x < s.stop, 0 ≤ s.E (s.u x)
  surface : s.f.d.P (s.u s.stop) = 0
  boundary : 0 < s.f.d.H (s.u s.stop) ∧ 0 < s.f.he (s.u s.stop) ∧
    0 < s.f.r (s.u s.stop) ∧ 0 < s.f.j (s.u s.stop)
  cz : ContinuousOn (s.f.d.z ∘ s.u) (Iic s.stop)
  cP : ContinuousOn (s.f.d.P ∘ s.u) (Iic s.stop)
  cH : ContinuousOn (s.f.d.H ∘ s.u) (Iic s.stop)
  cJ : ContinuousOn (s.f.d.J ∘ s.u) (Iic s.stop)
  cr : ContinuousOn (s.f.r ∘ s.u) (Iic s.stop)
  cj : ContinuousOn (s.f.j ∘ s.u) (Iic s.stop)
  che : ContinuousOn (s.f.he ∘ s.u) (Iic s.stop)
  cve : ContinuousOn (s.f.ve ∘ s.u) (Iic s.stop)
  ch₂ : ContinuousOn (s.f.h₂ ∘ s.u) (Iic s.stop)
  cv₂ : ContinuousOn (s.f.v₂ ∘ s.u) (Iic s.stop)
  centerZ : Tendsto (s.f.d.z ∘ s.u) atBot (𝓝 0)
  centerP : Tendsto (s.f.d.P ∘ s.u) atBot (𝓝 0)
  centerη : Tendsto (s.f.η ∘ s.u) atBot (𝓝 0)
  centerT : Tendsto (s.f.t₂ ∘ s.u) atBot (𝓝 (1/2))
  centerB : Tendsto (s.f.B₂ ∘ s.u) atBot (𝓝 0)

/-- E ≤ 3z is the order condition on mean density. -/
def Ordered : Prop := ∀ x < s.stop, s.E (s.u x) ≤ 3*s.f.d.z (s.u x)

namespace Regular

variable {s : Star} (h : s.Regular) {x : ℝ}
include h

theorem hpos (hx : x ≤ s.stop) : 0 < s.f.d.h (s.u x) :=
  Real.sqrt_pos.mpr (h.compact x hx).2

theorem hsquare (hx : x ≤ s.stop) :
    s.f.d.h (s.u x)^2 = 1-2*s.f.d.z (s.u x) := Real.sq_sqrt (h.compact x hx).2.le

theorem nonneg (hx : x ≤ s.stop) : 0 ≤ s.f.d.P (s.u x) := by
  rcases hx.eq_or_lt with rfl|a
  · exact h.surface.ge
  · exact (h.pressure _ a).le

theorem active (hx : x ≤ s.stop) : 0 < s.f.sp (s.u x) :=
  add_pos_of_pos_of_nonneg (h.compact x hx).1 (h.nonneg hx)

theorem tpos (hx : x ≤ s.stop) : 0 < s.path.t x :=
  div_pos (h.active hx) (h.hpos hx)

theorem product (hx : x ≤ s.stop) :
    s.f.d.h (s.u x)*s.path.t x = s.f.sp (s.u x) :=
  mul_div_cancel₀ _ (h.hpos hx).ne'

theorem pressure_identity (hx : x ≤ s.stop) :
    2*s.f.d.P (s.u x) = s.path.A x^2-1-s.path.t x^2 := by
  have he := h.product hx
  unfold Projection.Fields.sp at he
  change _ = (s.f.d.h (s.u x)+s.path.t x)^2-1-s.path.t x^2
  linarith only [h.hsquare hx,he]

theorem low (hx : x ≤ s.stop) : 1 < s.path.A x := by
  have hp : 0 < s.path.A x := add_pos (h.hpos hx) (h.tpos hx)
  nlinarith only [hp,h.pressure_identity hx,h.nonneg hx,pow_pos (h.tpos hx) 2]

theorem input (hx : x ≤ s.stop) : s.path.A x-1 ≤ s.path.t x := by
  change s.f.d.h (s.u x) + s.path.t x-1 ≤ _
  nlinarith only [h.hsquare hx,(h.compact x hx).1]

theorem cap (hx : x < s.stop) : s.path.t x < V (s.path.A x) := by
  have hl := h.low hx.le
  nlinarith only [V_pos hl,V_square hl,h.pressure_identity hx.le,h.pressure _ hx]

theorem endpt : s.path.t s.stop = V (s.path.A s.stop) := by
  have hl := h.low (x := s.stop) le_rfl
  nlinarith only [V_pos hl,V_square hl,h.pressure_identity (x := s.stop) le_rfl,
    h.surface,h.tpos (x := s.stop) le_rfl]

theorem sources (hx : x < s.stop) :
    -s.path.A x ≤ s.path.ℓ x ∧ s.path.matter x = s.E (s.u x)+s.f.d.P (s.u x) := by
  have hh : s.path.A x-s.path.t x = s.f.d.h (s.u x) := add_sub_cancel_right _ _
  apply Region.matter_inputs (h.tpos hx.le) (hh.symm ▸ h.hpos hx.le)
    (h.density x hx) (h.nonneg hx.le) (h.pressure_identity hx.le)
  rw [hh,h.product hx.le]
  rfl

theorem signs (hx : x ≤ s.stop) :
    0 < s.f.d.H (s.u x) ∧ 0 < s.f.he (s.u x) ∧ 0 < s.f.r (s.u x) ∧ 0 < s.f.j (s.u x) := by
  rcases hx.eq_or_lt with rfl|a
  · exact h.boundary
  have g := h.phase x a
  exact ⟨g.dipole.mode,g.homogeneous,g.radius,g.metric⟩

theorem N_pos (hx : x ≤ s.stop) : 0 < s.f.N (s.u x) := by
  obtain ⟨hh,_,hr,hj⟩ := h.signs hx
  exact pow_pos (div_pos (mul_pos hj hh) hr) 2

end Regular
end Star
end KerrGaps.Hartle
