import KerrGaps.SharpExteriorChain

/-!
# Pointwise changes of variables for the exterior quadrupole

All identities hold at a fixed stellar sphere. The chart values are joined
to the actual flow in SharpExterior.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source

structure Chart (A t W T v h C ρ X θ : ℝ) : Prop where
  geom : Region.Geometry A t v
  hdef : h = A-v
  cdef : C = h*v
  rdef : ρ = Region.rho t v
  xdef : X = Region.X A v W
  tdef : θ = Region.theta A t v T

namespace Chart

variable {A t W T v h C ρ X θ : ℝ} (g : Chart A t W T v h C ρ X θ)

include g

theorem hp : 0 < h := g.hdef.symm ▸ g.geom.posH
theorem cp : 0 < C := g.cdef.symm ▸ mul_pos g.hp g.geom.pos
theorem ks : h^2 = K C := by
  rw [g.cdef, g.hdef, K]
  linarith only [g.geom.vac]

theorem kp : 0 < K C := g.ks ▸ pow_pos g.hp 2

theorem compact : C = Source.compact (Region.beta A v) := by
  rw [g.cdef, g.hdef]
  exact g.geom.compactness

theorem ratio : h = (1-Region.beta A v)/(1+Region.beta A v) := by
  have hb := g.geom.posβ
  rw [g.hdef]
  exact (eq_div_iff (by positivity)).mpr g.geom.H_beta

theorem ha : h*A = 1-C := by
  rw [g.cdef, g.hdef]
  linarith only [g.geom.vac]

theorem ht : h*t = C*ρ := by
  have hv := g.geom.pos
  rw [g.cdef, g.rdef, Region.rho]
  field_simp

theorem htide : T = 2*h*t^2*θ := by
  have ht := g.geom.post
  have hh := g.hp
  rw [g.tdef, Region.theta, ← g.hdef]
  field_simp

theorem y : T/(2*h*v^2) = ρ^2*θ := by
  rw [g.hdef, g.rdef, g.tdef]
  exact (g.geom.vacuum_tide T).symm

theorem U : h*(W-4*h) = C*X := by
  have hv := g.geom.pos
  rw [g.cdef, g.xdef, Region.X, ← g.hdef]
  field_simp

theorem hW : h*W = w C (C*X) := by
  unfold w
  linarith only [g.U, g.ks]

theorem hh : h*(A-t) = a C ρ := by
  rw [mul_sub, g.ha, g.ht, a]

theorem hT : h*T = 2*C^2*(ρ^2*θ) := by
  rw [g.htide, show h*(2*h*t^2*θ) = 2*(h*t)^2*θ by ring, g.ht]
  ring

theorem hY : h*(T/t^2) = 2*K C*θ := by
  have ht := g.geom.post
  rw [g.htide, ← g.ks]
  field_simp

theorem rateA : Region.rateA A t = v^2*n ρ := by
  have hv := g.geom.pos
  rw [Region.rateA, ← g.geom.vac, g.rdef, Region.rho, n]
  field_simp

theorem rateV : A/v*(h*Region.rateA A t) = v*(1-C)*n ρ := by
  have hv := g.geom.pos
  rw [g.rateA, ← g.ha]
  field_simp

theorem rateH : h*Region.rateA A t - v*(1-C)*n ρ = -h*C*n ρ := by
  rw [g.rateA, ← g.ha, g.cdef, g.hdef]
  ring

theorem rateC : -h*C*n ρ*v + h*(v*(1-C)*n ρ) = Cdot C ρ := by
  unfold Cdot K
  rw [g.cdef]
  ring

theorem rateW : h^2*Region.rateW A t W = Wdot C ρ (C*X) := by
  unfold Region.rateW Wdot
  rw [← g.ha, ← g.hh, ← g.hW]
  ring

theorem rateU : -h*C*n ρ*(W-4*h) + h*(h*Region.rateW A t W-4*(-h*C*n ρ)) =
    Udot C ρ (C*X) := by
  unfold Udot
  rw [← g.rateW, ← g.ks]
  linear_combination -(C*n ρ)*g.U

theorem rateT : Region.rateT A t T = t^2*(4+2*(1-C)*θ-4*K C*θ^2) := by
  have ht := g.geom.post
  rw [Region.rateT, g.htide, ← g.ha, ← g.ks]
  field_simp
  ring

theorem rateY :
    (h*Region.rateT A t T*(2*h*v^2) -
      T*(2*(-h*C*n ρ)*v^2+2*h*(2*v*(v*(1-C)*n ρ))))/(2*h*v^2)^2 =
      ydot C ρ θ := by
  have hv := g.geom.pos
  have hh := g.hp
  rw [g.rateT, g.htide, g.rdef, Region.rho, ydot]
  field_simp
  ring

theorem damping : h*Projection.LQ A t T W = ell C ρ (C*X) θ := by
  unfold Projection.LQ ell
  rw [← g.ha, ← g.hh, ← g.hW, ← g.hY]
  ring

theorem source : h^3*Projection.SQ A t T W = sigma C ρ (C*X) θ := by
  have ht := g.geom.post
  unfold Projection.SQ sigma
  rw [show 4*ρ*C*K C/3 = 4*(C*ρ)*K C/3 by ring,
    show 2*θ*ρ^2*C^2 = 2*C^2*(ρ^2*θ) by ring, show 2*θ*K C = 2*K C*θ by ring,
    ← g.ha, ← g.hh, ← g.hW, ← g.hT, ← g.ht, ← g.hY, ← g.ks]
  field_simp

/-- Conversion of the two exterior derivative laws, stated in c. -/
theorem derivative_L (L M : ℝ) :
    (2*M-(4-6*C)*L)/(C*K C) * Cdot C ρ = Ldot C ρ L M := by
  have hk := g.kp
  have hc := g.cp
  unfold Cdot Ldot
  field_simp

theorem derivative_M (L M : ℝ) :
    (2*L-M)/C * Cdot C ρ = Mdot C ρ L M := by
  have hc := g.cp
  unfold Cdot Mdot
  field_simp

theorem derivative_beta :
    (v-(A-1)*(A/v))/v^2 * (h*Region.rateA A t) = h*Region.beta A v*n ρ := by
  rw [g.geom.beta_slope, ← mul_assoc, mul_comm _ h, mul_assoc,
    g.geom.beta_rate, g.rdef, n, mul_assoc]

end Chart

/-- The extra tide term needed for the joint comparison. -/
def tidePhysical (A W T : ℝ) : ℝ :=
  let v := V A
  let h := H A
  let C := h*v
  let y := T/(2*h*v^2)
  (W-h)^2 * (C*(2*(1-C)-h^2*y))/27

def physical (j : Level) (A W T Ve He δ : ℝ) : ℝ :=
  bare A W T Ve He δ + match j with
    | .bare => 0
    | .joint => tidePhysical A W T

def normalized (j : Level) (A W T Ve He δ : ℝ) : ℝ :=
  let v := V A
  let h := H A
  let C := h*v
  let U := h*(W-4*h)
  let y := T/(2*h*v^2)
  R j C U y (δ*Ve) (δ*He) / (K C)^2

/-- Equality to the physical level needs no assumptions on W or T. -/
theorem normalized_eq (j : Level) {A : ℝ} (ha : 1 < A) (W T Ve He δ : ℝ) :
    normalized j A W T Ve He δ = physical j A W T Ve He δ := by
  let h := H A
  let v := V A
  let C := h*v
  let U := h*(W-4*h)
  let y := T/(2*h*v^2)
  have hh : 0 < h := H_pos ha
  have hv : 0 < v := V_pos ha
  have hs : v^2 = A^2-1 := V_square ha
  have hk : K C = h^2 := by
    unfold K C h H
    change 1-2*((A-v)*v) = (A-v)^2
    linarith only [hs]
  have hc : h*A = 1-C := by
    unfold C h H
    change (A-v)*A = 1-(A-v)*v
    linarith only [hs]
  have hf : Projection.F A v T = (2*(1-C)+y*C*(1+2*C))/3 := by
    unfold Projection.F
    rw [← hc]
    change (2*A+T)*h/3 + T/(6*v) = _
    unfold y C
    field_simp
    ring
  have he : (static C U y + extra U y (δ*Ve) (δ*He))/(K C)^2 = bare A W T Ve He δ := by
    unfold static extra
    change _ = Projection.F A v T + (W-4*h)^2/36*(y*(1+C)-1+5*δ*((Ve+y*He)/h^2)/8)
    rw [hf, hk]
    unfold U
    field_simp
    ring
  have ht : tide C U y / (K C)^2 = tidePhysical A W T := by
    unfold tide
    change _ = (W-h)^2*(C*(2*(1-C)-h^2*y))/27
    rw [hk]
    unfold U
    field_simp
    ring
  cases j
  · exact (add_div _ _ _).trans (congrArg₂ (· + ·) he ht)
  · simpa only [normalized, R, physical, add_zero] using he

theorem surface_tide {x : Matching.Surface} (p : Matching.Admissible x)
    (hc : x.c = (1-x.h^2)/2) :
    tidePhysical x.A x.W x.T = (x.W-x.h)^2*x.Z/27 := by
  have hv := surface_V p hc
  have hh : H x.A = x.h := by rw [H, hv, Matching.Surface.A, add_sub_cancel_right]
  have hcv : x.h*x.V = x.c := mul_div_cancel₀ _ p.h.ne'
  have ht : x.T/(2*x.h*x.V^2) = x.t₂ := by
    unfold Matching.Surface.T
    exact mul_div_cancel_left₀ _ (mul_pos (mul_pos (by norm_num) p.h)
      (pow_pos (div_pos p.c p.h) 2)).ne'
  simp only [tidePhysical, hv, hh, hcv, ht]
  rfl

end KerrGaps.Sharp.Exterior
