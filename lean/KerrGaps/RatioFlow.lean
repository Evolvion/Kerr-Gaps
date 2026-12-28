import KerrGaps.RatioKernel
import KerrGaps.RatioRates

/-!
# Differentiating the two vacuum readouts on a star

Use the incoming derivatives of the projected data. The factor V-t is
extracted algebraically, so no regularity or division is needed at its
zero on the surface.
-/

noncomputable section
namespace KerrGaps.Ratio

open Set
open KerrGaps.Matching (dipoleInertia)

def readI (H c b : ℝ) : ℝ := (1-residue H b)/(2*c^3)

section Algebra

variable {A V H c U T b t : ℝ}

theorem Geometry.unit (g : Geometry A V H c) : H^2+2*H*V = 1 :=
  by linarith only [g.idC, g.comp]

private theorem inertia_chain (g : Geometry A V H c) (hb : 0 < b) (dA db : ℝ) :
    let dH := -H/V*dA
    let dc := H^2/V*dA
    let dx := (3*(2*H*dH)*(1+b*H) - 3*H^2*(db*H+b*dH))/(1+b*H)^2
    (-dx*(2*c^3) - (1-residue H b)*(2*(3*c^2*dc)))/(2*c^3)^2 =
      partialI H c b * (db + phi A V b/V^2*dA) := by
  have hh := g.posH
  have hv := g.pos
  have ha : A = H+V := by linarith only [g.red]
  dsimp only
  unfold residue partialI phi
  rw [ha, g.comp]
  field_simp
  linear_combination dA*(2*H*b+1) * g.unit

theorem inertia_difference (s t b : ℝ) (g : Geometry (s-1) V H c) :
    Coupling.bRate s t b + phi (s-1) V b/V^2*Coupling.geom s t =
      (V-t)*(4*b+2*(V+t)/V^2*phi (s-1) V b) := by
  have hv := g.pos
  unfold Coupling.geom Coupling.bRate phi
  rw [← g.vac]
  field_simp
  ring

private theorem tide_chain (g : Geometry A V H c) (k : Kernel A V U)
    (ht : 0 < T) (dA dT : ℝ) :
    let dV := A/V*dA
    let dU := V^3*dA
    let N := 4*A-T/V^2
    let D := V^5-U*N
    let dN := 4*dA-(dT*V^2-T*(2*V*dV))/(V^2)^2
    let dD := 5*V^4*dV-(dU*N+U*dN)
    (dN*(15*D)-N*(15*dD))/(15*D)^2 =
      (1+15*tide A V U T*U)^2/(15*V^7)*(((T/V^2)^2-A*(T/V^2)-4)*dA-dT) := by
  have hv := g.pos
  have hd := k.den g.posA hv ht
  have hr : 1+15*tide A V U T*U = V^5/(V^5-U*(4*A-T/V^2)) := by
    apply (eq_div_iff hd.ne').mpr
    have he := (div_mul_cancel₀ (4*A-T/V^2) (mul_pos (by norm_num : (0:ℝ) < 15) hd).ne')
    unfold tide
    linarith only [congrArg (fun z => z*U) he]
  dsimp only
  rw [hr]
  generalize he : V^5-U*(4*A-T/V^2) = D at hd ⊢
  field_simp
  rw [← he]
  field_simp
  linear_combination (4*dA*V^9) * g.vac

theorem tide_difference (s : ℝ) (g : Geometry (s-1) V H c) (ht : 0 < t) (T : ℝ) :
    ((T/V^2)^2-(s-1)*(T/V^2)-4)*Coupling.geom s t-Coupling.tRate s t T =
      (V-t)*(V+t)*((T/V^2)^2*(V^2/t^2+2)-4-2*(s-1)*(T/V^2)) := by
  have hv := g.pos
  unfold Coupling.geom Coupling.tRate
  rw [← g.vac]
  field_simp
  ring

end Algebra

namespace Profile

variable {R : ℝ} (p : Coupling.Star R)

def A (x : ℝ) : ℝ := p.s x-1
def V (x : ℝ) : ℝ := Real.sqrt (A p x^2-1)
def H (x : ℝ) : ℝ := A p x-V p x
def c (x : ℝ) : ℝ := H p x*V p x
def U (x : ℝ) : ℝ := primitive (V p x)
def I (x : ℝ) : ℝ := readI (H p x) (c p x) (p.b x)
def L (x : ℝ) : ℝ := tide (A p x) (V p x) (U p x) (p.T x)
def iRate (x : ℝ) : ℝ := rateI (A p x) (V p x) (H p x) (c p x) (p.b x) (p.t x)
def lRate (x : ℝ) : ℝ := rateL (A p x) (V p x) (U p x) (L p x) (p.T x/V p x^2) (p.t x)
def speed (x : ℝ) : ℝ := p.scale x*(V p x-p.t x)
def dA (x : ℝ) : ℝ := p.scale x*Coupling.geom (p.s x) (p.t x)

variable {x : ℝ}

theorem geometry (hx : x ∈ Ioc 0 R) : Geometry (A p x) (V p x) (H p x) (c p x) := by
  have ha : 1 < A p x := by unfold A; linarith only [(p.bounds x hx).1]
  have hp : 0 < A p x^2-1 := by nlinarith
  exact ⟨ha, Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le, rfl, rfl⟩

theorem posT (hx : x ∈ Ioc 0 R) : 0 < p.T x := (p.bounds x hx).2.2.2.2.1

theorem post (hx : x ∈ Ioc 0 R) : 0 < p.t x := by
  obtain ⟨hs, _, ht, _⟩ := p.bounds x hx
  linarith only [hs, ht]

theorem dipole (hx : x ∈ Ioc 0 R) : 0 < p.b x ∧ p.b x < 2 := by
  have hs := (p.bounds x hx).1
  have hb := p.root_pos.trans_le (p.reference x hx).1
  exact ⟨hb.trans (Coupling.dipole_lower p (Ioc_subset_Icc_self hx)),
    (Coupling.dipole_upper p hx).trans ((div_lt_iff₀ (by linarith only [hs])).mpr
      (by linarith only [hs]))⟩

theorem inertia_eq (hx : x ∈ Ioc 0 R) :
    I p x = dipoleInertia (A p x) (p.b x) (H p x) :=
  (inertia_formula (geometry p hx) (dipole p hx).1).symm

theorem deriv_A (hx : x ∈ Ioc 0 R) : HasDerivWithinAt (A p) (dA p x) (Iic x) x :=
  (p.ds x hx).sub_const 1

theorem deriv_V (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (V p) (A p x/V p x*dA p x) (Iic x) x := by
  have g := geometry p hx
  have he : A p x^2-1 ≠ 0 := by rw [← g.vac]; exact pow_ne_zero _ g.pos.ne'
  unfold V
  convert (((deriv_A p hx).fun_pow 2).sub_const 1).sqrt he using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem deriv_H (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (H p) (-H p x/V p x*dA p x) (Iic x) x := by
  have hv := (geometry p hx).pos
  unfold H
  convert (deriv_A p hx).fun_sub (deriv_V p hx) using 1
  field_simp
  ring

theorem deriv_c (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (c p) (H p x^2/V p x*dA p x) (Iic x) x := by
  have hv := (geometry p hx).pos
  unfold c
  convert (deriv_H p hx).fun_mul (deriv_V p hx) using 1
  unfold H
  field_simp
  ring

theorem deriv_U (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (U p) (V p x^3*dA p x) (Iic x) x := by
  have g := geometry p hx
  have hv := g.pos
  have ha := g.posA
  convert (primitive_derivative hv.le).comp_hasDerivWithinAt x (deriv_V p hx) using 1
  · rfl
  rw [g.root_eq]
  field_simp

theorem deriv_I (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (I p) (speed p x*iRate p x) (Iic x) x := by
  have g := geometry p hx
  have hh := g.posH
  have hc := g.posC
  have hb := (dipole p hx).1
  have hd := ((deriv_H p hx).fun_pow 2).const_mul 3
  have he := ((p.db x hx).fun_mul (deriv_H p hx)).const_add 1
  have hn := (hd.fun_div he (show 1+p.b x*H p x ≠ 0 by positivity)).const_sub 1
  have hf := ((deriv_c p hx).fun_pow 3).const_mul 2
  convert hn.fun_div hf (show 2*c p x^3 ≠ 0 by positivity) using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [← show residue (H p x) (p.b x) = 3*H p x^2/(1+p.b x*H p x) from rfl,
    inertia_chain g hb]
  unfold speed iRate dA rateI
  have he' := inertia_difference (p.s x) (p.t x) (p.b x) g
  change _ + phi (A p x) _ _ / _ * _ = _ * (4*_ + _ * phi (A p x) _ _) at he'
  linear_combination -(p.scale x * partialI (H p x) (c p x) (p.b x)) * he'

theorem deriv_L (hx : x ∈ Ioc 0 R) :
    HasDerivWithinAt (L p) (speed p x*lRate p x) (Iic x) x := by
  have g := geometry p hx
  have hv := g.pos
  have ht := post p hx
  have hT := posT p hx
  have hd := g.kernel.den g.posA hv hT
  have he := (p.dT x hx).fun_div ((deriv_V p hx).fun_pow 2) (pow_ne_zero _ hv.ne')
  have hn := ((deriv_A p hx).const_mul 4).fun_sub he
  have hf := (((deriv_V p hx).fun_pow 5).fun_sub ((deriv_U p hx).fun_mul hn)).const_mul 15
  convert hn.fun_div hf (mul_pos (by norm_num : (0:ℝ) < 15) hd).ne' using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [tide_chain g (U := U p x) g.kernel hT]
  unfold speed lRate dA rateL L
  have he' := tide_difference (p.s x) g ht (p.T x)
  change ((_ ^ 2 - A p x * _ - 4) * _ - _) =
    _ * (_^2 * _ - 4 - 2*A p x*_) at he'
  linear_combination -(p.scale x * ((1+15*tide (A p x) (V p x) (U p x) (p.T x)*U p x)^2 /
    (15*V p x^7))) * he'

end Profile
end KerrGaps.Ratio
end
