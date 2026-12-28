import KerrGaps.SharpExteriorChart

/-!
# Chain rule along the projected stellar orbit

The Legendre laws may be provided in compactness coordinates. The A
derivatives, right derivatives in stellar time and all chart conversions
then follow by differentiation.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source Set Filter
open scoped Topology

def C (A : ℝ) : ℝ := H A*V A
def B (A : ℝ) : ℝ := Region.beta A (V A)
def U (A W : ℝ) : ℝ := H A*(W-4*H A)
def Y (A T : ℝ) : ℝ := T/(2*H A*(V A)^2)

/-- The exterior derivatives after composing with C(A). -/
structure Laws (Ve He : ℝ → ℝ) (A : ℝ) : Prop where
  dV : HasDerivAt Ve ((2*He A-(4-6*C A)*Ve A)/(C A*K (C A)) * (K (C A)/V A)) A
  dH : HasDerivAt He ((2*Ve A-He A)/C A * (K (C A)/V A)) A

theorem V_deriv {A : ℝ} (ha : 1 < A) : HasDerivAt V (A/V A) A := by
  have hn : A^2-1 ≠ 0 := by nlinarith
  apply ((((hasDerivAt_id' A).fun_pow 2).sub_const 1).sqrt hn).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold V
  ring

theorem C_deriv {A : ℝ} (ha : 1 < A) : HasDerivAt C (K (C A)/V A) A := by
  have hv := V_pos ha
  have hh : K (C A) = (A-V A)^2 := by
    unfold K C H
    linarith only [V_square ha]
  have h := V_deriv ha
  apply (((hasDerivAt_id' A).fun_sub h).fun_mul h).congr_deriv
  rw [hh]
  field_simp
  ring

theorem B_deriv {A : ℝ} (ha : 1 < A) :
    HasDerivAt B ((V A-(A-1)*(A/V A))/(V A)^2) A := by
  apply (((hasDerivAt_id' A).sub_const 1).fun_div (V_deriv ha) (V_pos ha).ne').congr_deriv
  ring

/-- Legendre differential equations as printed, with c as independent variable. -/
theorem Laws.of_compactness {A : ℝ} (ha : 1 < A) {v h : ℝ → ℝ}
    (hv : HasDerivAt v ((2*h (C A)-(4-6*C A)*v (C A))/(C A*K (C A))) (C A))
    (hh : HasDerivAt h ((2*v (C A)-h (C A))/C A) (C A)) :
    Laws (v ∘ C) (h ∘ C) A :=
  ⟨hv.comp A (C_deriv ha), hh.comp A (C_deriv ha)⟩

def ρ (p : Region.Path) (x : ℝ) : ℝ := Region.rho (p.t x) (V (p.A x))
def χ (p : Region.Path) (x : ℝ) : ℝ := Region.X (p.A x) (V (p.A x)) (p.W x)
def θ (p : Region.Path) (x : ℝ) : ℝ := Region.theta (p.A x) (p.t x) (V (p.A x)) (p.T x)
def scale (p : Region.Path) (x : ℝ) : ℝ := H (p.A x)*p.A x

variable {p : Region.Path} {b x : ℝ} {Ve He : ℝ → ℝ} (f : Region.Flow p b)
  (hx : x < b) (cap : p.t x ≤ V (p.A x))

include f hx

theorem scale_pos : 0 < scale p x := mul_pos (H_pos (f.low x hx.le)) (f.posA x hx.le)

theorem weighted {u : ℝ → ℝ} {d : ℝ}
    (h : HasDerivWithinAt u (d / p.A x) (Ici x) x) :
    D x (scale p x) u (H (p.A x)*d) := by
  refine D.of_right h ?_ (scale_pos f hx)
  have ha := f.posA x hx.le
  unfold scale
  field_simp

theorem dA : D x (scale p x) p.A (H (p.A x)*Region.rateA (p.A x) (p.t x)) :=
  weighted f hx (f.da x hx)

include cap

theorem chart :
    Chart (p.A x) (p.t x) (p.W x) (p.T x) (V (p.A x)) (H (p.A x))
      (C (p.A x)) (ρ p x) (χ p x) (θ p x) := by
  have ha := f.low x hx.le
  exact ⟨(restrict f hx.le).geometry (V_pos ha) (V_square ha) cap, rfl, rfl, rfl, rfl, rfl⟩

theorem dV : D x (scale p x) (fun u => V (p.A u))
    (V (p.A x)*(1-C (p.A x))*n (ρ p x)) :=
  ((dA f hx).comp (V_deriv (f.low x hx.le))).change_rate (chart f hx cap).rateV

theorem dH : D x (scale p x) (fun u => H (p.A u))
    (-H (p.A x)*C (p.A x)*n (ρ p x)) :=
  ((dA f hx).sub (dV f hx cap)).change_rate (chart f hx cap).rateH

theorem dC : D x (scale p x) (fun u => C (p.A u))
    (Cdot (C (p.A x)) (ρ p x)) :=
  ((dH f hx cap).mul (dV f hx cap)).change_rate (chart f hx cap).rateC

theorem dU : D x (scale p x) (fun u => U (p.A u) (p.W u))
    (Udot (C (p.A x)) (ρ p x) (C (p.A x)*χ p x)) :=
  ((dH f hx cap).mul ((weighted f hx (f.dw x hx)).sub
    ((dH f hx cap).scale 4))).change_rate (chart f hx cap).rateU

theorem dY : D x (scale p x) (fun u => Y (p.A u) (p.T u))
    (ydot (C (p.A x)) (ρ p x) (θ p x)) := by
  have g := chart f hx cap
  have hden := ((dH f hx cap).scale 2).mul (dV f hx cap).sq
  exact ((weighted f hx (f.dT x hx)).div hden
    (mul_pos (mul_pos (by norm_num) g.hp) (pow_pos g.geom.pos 2)).ne').change_rate g.rateY

theorem dB : D x (scale p x) (fun u => B (p.A u))
    (H (p.A x)*B (p.A x)*n (ρ p x)) :=
  ((dA f hx).comp (B_deriv (f.low x hx.le))).change_rate (chart f hx cap).derivative_beta

theorem compact_rate :
    K (C (p.A x))/V (p.A x)*(H (p.A x)*Region.rateA (p.A x) (p.t x)) =
      Cdot (C (p.A x)) (ρ p x) := by
  have g := chart f hx cap
  have hv := g.geom.pos
  rw [g.rateA, Cdot]
  unfold C
  field_simp

theorem dVe (laws : Laws Ve He (p.A x)) :
    D x (scale p x) (fun u => Ve (p.A u))
      (Ldot (C (p.A x)) (ρ p x) (Ve (p.A x)) (He (p.A x))) := by
  apply ((dA f hx).comp laws.dV).change_rate
  rw [mul_assoc, compact_rate f hx cap]
  exact (chart f hx cap).derivative_L _ _

theorem dHe (laws : Laws Ve He (p.A x)) :
    D x (scale p x) (fun u => He (p.A u))
      (Mdot (C (p.A x)) (ρ p x) (Ve (p.A x)) (He (p.A x))) := by
  apply ((dA f hx).comp laws.dH).change_rate
  rw [mul_assoc, compact_rate f hx cap]
  exact (chart f hx cap).derivative_M _ _

variable {z : ℝ → ℝ} {dz : ℝ} (laws : Laws Ve He (p.A x)) (hz : D x (scale p x) z dz)

include laws hz

theorem dL : D x (scale p x) (fun u => z u*Ve (p.A u))
    (Ldot (C (p.A x)) (ρ p x) (z x*Ve (p.A x)) (z x*He (p.A x)) + dz*Ve (p.A x)) := by
  apply (hz.mul (dVe f hx cap laws)).change_rate
  unfold Ldot
  ring

theorem dM : D x (scale p x) (fun u => z u*He (p.A u))
    (Mdot (C (p.A x)) (ρ p x) (z x*Ve (p.A x)) (z x*He (p.A x)) + dz*He (p.A x)) := by
  apply (hz.mul (dHe f hx cap laws)).change_rate
  unfold Mdot
  ring

/-- Value of the numerator and its scaled derivative along an orbit. -/
def value (j : Level) (C ρ X θ Ve He δ : ℝ) : ℝ :=
  R j C (C*X) (ρ^2*θ) (δ*Ve) (δ*He)

def rate (j : Level) (C ρ X θ Ve He δ f : ℝ) : ℝ :=
  let L := δ*Ve
  let M := δ*He
  dR j C (C*X) (ρ^2*θ) L M (Cdot C ρ) (Udot C ρ (C*X)) (ydot C ρ θ)
    (Ldot C ρ L M + f*Ve) (Mdot C ρ L M + f*He)

theorem dNumerator (j : Level) :
    D x (scale p x) (fun u => R j (C (p.A u)) (U (p.A u) (p.W u)) (Y (p.A u) (p.T u))
      (z u*Ve (p.A u)) (z u*He (p.A u)))
      (rate j (C (p.A x)) (ρ p x) (χ p x) (θ p x) (Ve (p.A x)) (He (p.A x)) (z x) dz) := by
  have g := chart f hx cap
  apply (D.level (dC f hx cap) (dU f hx cap) (dY f hx cap)
    (dL f hx cap laws hz) (dM f hx cap laws hz) j).change_rate
  dsimp only [U, Y]
  rw [g.U, g.y]
  rfl

theorem dNormalized (j : Level) :
    let A := p.A x
    let C₀ := C A
    let v := value j C₀ (ρ p x) (χ p x) (θ p x) (Ve A) (He A) (z x)
    let dv := rate j C₀ (ρ p x) (χ p x) (θ p x) (Ve A) (He A) (z x) dz
    D x (scale p x)
      (fun u => normalized j (p.A u) (p.W u) (p.T u) (Ve (p.A u)) (He (p.A u)) (z u))
      ((dv+4*C₀*n (ρ p x)*v)/(K C₀)^2) := by
  have g := chart f hx cap
  have hk := g.kp
  apply ((dNumerator f hx cap laws hz j).div
    (dC f hx cap).k.sq (pow_pos hk 2).ne').change_rate
  dsimp only [U, Y, Cdot, value]
  rw [g.U, g.y]
  field_simp
  ring

end KerrGaps.Sharp.Exterior
