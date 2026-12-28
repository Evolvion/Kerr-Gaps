import KerrGaps.RigidityBridgeInertia

/-!
# Electric vacuum matching in normalized time

The electric coefficient at a general cut is the same Schwarzschild
quotient as in the ratio comparison. The projected path supplies right
derivatives in logarithmic time. In particular the derivative formula
at a vacuum cut requires no division by the pressure factor.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Sharp Sharp.Exterior

/-- The locally matched electric quadrupole. -/
def electric (p : Region.Path) (x : ℝ) : ℝ :=
  Ratio.tide (p.A x) (V (p.A x)) (Ratio.primitive (V (p.A x))) (p.T x)

def electricRate (p : Region.Path) (x : ℝ) : ℝ :=
  Ratio.rateL (p.A x) (V (p.A x)) (Ratio.primitive (V (p.A x)))
    (electric p x) (p.T x / V (p.A x)^2) (p.t x)

private theorem electric_quotient {v U N : ℝ} (hd : 0 < v^5-U*N)
    (a dA dN : ℝ) :
    let D := v^5-U*N
    let dD := 5*v^4*(a/v*dA)-(v^3*dA*N+U*dN)
    let L := N/(15*D)
    (dN*(15*D)-N*(15*dD))/(15*D)^2 =
      (1+15*L*U)^2/(15*v^7) * (v^2*dN + (N^2-5*a*N)*dA) := by
  dsimp only
  have he : 1+15*(N/(15*(v^5-U*N)))*U = v^5/(v^5-U*N) := by
    generalize hf : v^5-U*N = D at hd ⊢
    field_simp
    rw [← hf]
    ring
  rw [he]
  field_simp
  ring

private theorem numerator {a v H c : ℝ} (g : Ratio.Geometry a v H c) (T dA dT : ℝ) :
    let N := 4*a-T/v^2
    let dN := 4*dA-(dT*v^2-T*(2*v*(a/v*dA)))/(v^2)^2
    v^2*dN + (N^2-5*a*N)*dA = ((T/v^2)^2-a*(T/v^2)-4)*dA-dT := by
  have hv := g.pos
  dsimp only
  field_simp
  linear_combination 4*dA*v^4 * g.vac

variable {p : Region.Path} {x r : ℝ}

theorem electric_cont (f : Region.Flow p r) : ContinuousOn (electric p) (Iic r) := by
  have hv := cont_V f
  have hu : ContinuousOn (fun z => Ratio.primitive (V (p.A z))) (Iic r) := by
    intro z hz
    exact (Ratio.primitive_derivative (V_pos (f.low z hz)).le).continuousAt.comp_continuousWithinAt_of_eq
      (hv z hz) rfl
  have hn := (f.ca.const_mul 4).sub (f.cT.div (hv.pow 2)
    (fun z hz => pow_ne_zero _ (V_pos (f.low z hz)).ne'))
  refine hn.div (((hv.pow 5).sub (hu.mul hn)).const_mul 15) ?_
  intro z hz
  have g := vacuum_geometry (f.low z hz)
  exact (mul_pos (by norm_num) (g.kernel.den g.posA g.pos (f.T_pos z hz))).ne'

/-- The vacuum factor V-t is exact on the full past of the path. -/
theorem electric_derivative (f : Region.Flow p r) (hx : x < r) :
    HasDerivWithinAt (electric p)
      ((V (p.A x)-p.t x) / p.A x * electricRate p x) (Ici x) x := by
  have g := vacuum_geometry (f.low x hx.le)
  have hv := g.pos
  have ha := g.posA
  have hd := g.kernel.den ha hv (f.T_pos x hx.le)
  have dA := f.da x hx
  have dV := (V_deriv g.low).comp_hasDerivWithinAt x dA
  have dU : HasDerivWithinAt (fun z => Ratio.primitive (V (p.A z)))
      (V (p.A x)^3 * (Region.rateA (p.A x) (p.t x) / p.A x)) (Ici x) x := by
    apply ((Ratio.primitive_derivative hv.le).comp_hasDerivWithinAt x dV).congr_deriv
    rw [g.root_eq]
    field_simp
  have dN := (dA.const_mul 4).fun_sub ((f.dT x hx).fun_div (dV.fun_pow 2)
    (pow_ne_zero _ hv.ne'))
  have dD := ((dV.fun_pow 5).fun_sub (dU.fun_mul dN)).const_mul 15
  apply (dN.fun_div dD (mul_pos (by norm_num : (0:ℝ) < 15) hd).ne').congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply]
  rw [electric_quotient hd,numerator g]
  have hg : Ratio.Geometry (p.A x+1-1) (V (p.A x)) (H (p.A x)) (C (p.A x)) := by
    rw [add_sub_cancel_right]
    exact g
  have h := Ratio.tide_difference (p.A x+1) hg (f.post x hx.le) (p.T x)
  unfold Coupling.geom Coupling.tRate at h
  rw [add_sub_cancel_right] at h
  rw [← show Ratio.tide (p.A x) (V (p.A x)) (Ratio.primitive (V (p.A x))) (p.T x) =
    (4*p.A x - p.T x / V (p.A x)^2) / (15*(V (p.A x)^5 -
      Ratio.primitive (V (p.A x))*(4*p.A x - p.T x / V (p.A x)^2))) from rfl]
  unfold electricRate Ratio.rateL electric Region.rateA Region.rateT
  linear_combination ((1 + 15 * Ratio.tide (p.A x) (V (p.A x))
    (Ratio.primitive (V (p.A x))) (p.T x) * Ratio.primitive (V (p.A x)))^2 /
    (15*V (p.A x)^7) / p.A x) * h

end KerrGaps.Rigidity.Bridge
