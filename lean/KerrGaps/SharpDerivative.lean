import KerrGaps.SharpJoin

/-!
# Differentiating the spin comparison along the stellar flow

The reference Q is needed only for A≥5/3. At a transition the derivative
is taken within the intersection of this branch and the forward ray.
-/

noncomputable section
namespace KerrGaps.Sharp

open Set Filter
open scoped Topology

/-- The extra equation beyond the four background equations of Region.Flow. -/
def Projected (p : Region.Path) (q : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x < R, HasDerivWithinAt q
    ((Projection.LQ (p.A x) (p.t x) (p.T x) (p.W x) * q x +
      Projection.SQ (p.A x) (p.t x) (p.T x) (p.W x)) / p.A x) (Ici x) x

theorem level_chain {U L k z X : ℝ → ℝ} {dU dL dk dz dX x : ℝ} {S : Set ℝ}
    (m p g : ℝ) (hu : HasDerivWithinAt U dU S x) (hl : HasDerivWithinAt L dL S x)
    (hk : HasDerivWithinAt k dk S x) (hz : HasDerivWithinAt z dz S x)
    (hx : HasDerivWithinAt X dX S x) :
    HasDerivWithinAt (fun y => Spin.level (U y) (L y) m (k y) p g (z y) (X y))
      (dU+dL*z x-dk*X x + Spin.levelB (L x) m p g (z x) (X x)*dz -
        Spin.levelT (k x) p g (z x)*dX) S x := by
  have hz₂ := hz.fun_pow 2
  have hP := (hu.fun_add (hl.fun_mul hz)).fun_add (hz₂.const_mul m)
  have hK := (hk.fun_add (hz.const_mul p)).fun_add (hz₂.const_mul g)
  apply (hP.fun_sub (hK.fun_mul hx)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold Spin.levelB Spin.levelT
  ring

/-- Convert the chain rule in τ to the paper's residual, scaled by A. -/
theorem chain_algebra (A t W T B' Q' Z X q P Pb PT : ℝ) :
    let da := Region.rateA A t / A
    let db := Coupling.bRate (A+1) t (W-2*A)/A
    let dT := Region.rateT A t T/A
    let PA := Spin.levelA A B' Q' (15/8) (3/20) Z X Pb PT
    (Projection.LQ A t T W * q + Projection.SQ A t T W)/A -
      (Q'*da + 15/8*da*Z - 3/20*da*X + Pb*(db-B'*da) - PT*(2*(A+1)*da-dT)) =
    Region.damping A t W T/A * (q-P) + Spin.rate A t (W-2*A) T P PA Pb PT/A := by
  dsimp only
  rw [Projection.source_eq]
  unfold Spin.rate Spin.levelA Projection.LQ Region.damping Region.rateA Region.rateT
    Coupling.bRate
  ring

variable {p : Region.Path} {R : ℝ} {q : ℝ → ℝ} (f : Region.Flow p R)
  (c : Reference) (j : JoinData)

include f

theorem inner_cont (hq : ContinuousOn q (Iic R)) :
    ContinuousOn (innerGap c j p q) (Iic R ∩ p.A ⁻¹' Ici (5/3)) := by
  let S := Iic R ∩ p.A ⁻¹' Ici (5/3)
  have sub : S ⊆ Iic R := inter_subset_left
  have hA := f.ca.mono sub
  have hz := (cont_Z f c).mono sub
  have hQ : ContinuousOn (fun x => c.Q (p.A x)) S := by
    intro x hx
    exact (c.dq _ ⟨hx.2, f.high x hx.1⟩).continuousWithinAt.comp
      (hA x hx) (fun _ hy => hy.2)
  have hL : ContinuousOn (fun x => j.L + (15/8)*(p.A x-5/3)) S :=
    continuousOn_const.add ((hA.sub continuousOn_const).const_mul _)
  have hk : ContinuousOn (fun x => j.k + (3/20)*(p.A x-5/3)) S :=
    continuousOn_const.add ((hA.sub continuousOn_const).const_mul _)
  have hX := (((cont_s f).mono sub).pow 2).sub (f.cT.mono sub)
  exact (hq.mono sub).sub (((hQ.add (hL.mul hz)).add ((hz.pow 2).const_mul j.m)).sub
    (((hk.add (hz.const_mul j.p)).add ((hz.pow 2).const_mul j.g)).mul hX))

theorem inner_derivative (hq : Projected p q R) (x : ℝ) (hx : x < R)
    (hi : 5/3 ≤ p.A x) :
    HasDerivWithinAt (innerGap c j p q)
      (damping p x * innerGap c j p q x +
        (c.slice j (p.A x)).residual (p.t x) (Z c p x) (p.T x) / p.A x)
      (Ici x ∩ p.A ⁻¹' Ici (5/3)) x := by
  let S := Ici x ∩ p.A ⁻¹' Ici (5/3)
  have sub : S ⊆ Ici x := inter_subset_left
  have ha := (f.da x hx).mono sub
  have hQ := (c.dq _ ⟨hi, f.high x hx.le⟩).comp x ha
    (show MapsTo p.A S (Ici (5/3)) from fun _ hy => hy.2)
  have hL := ((ha.sub_const (5/3)).const_mul (15/8)).const_add j.L
  have hk := ((ha.sub_const (5/3)).const_mul (3/20)).const_add j.k
  have hX := ((ha.add_const 1).fun_pow 2).fun_sub ((f.dT x hx).mono sub)
  have hP := level_chain j.m j.p j.g hQ hL hk ((dZ f c x hx).mono sub) hX
  apply (((hq x hx).mono sub).fun_sub hP).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  let d := c.slice j (p.A x)
  have he : (c.slice j (p.A x)).B + Z c p x = p.W x-2*p.A x := by
    change c.B (p.A x) + (b p x-c.B (p.A x)) = b p x
    rw [add_sub_cancel]
  unfold Slice.residual
  rw [he]
  exact chain_algebra (p.A x) (p.t x) (p.W x) (p.T x) d.B' d.Q' (Z c p x)
    (d.N-p.T x) (q x) (d.P (Z c p x) (p.T x)) (d.Pb (Z c p x) (p.T x)) (d.PT (Z c p x))

/-- The numerical enclosure only concerns reference data as functions of A. -/
def Checks (c : Reference) (j : JoinData) : Prop :=
  ∀ A ∈ Ico (5/3 : ℝ) 3, (c.slice j A).Controls

theorem inner_residual (cap : ∀ y ≤ R, p.t y ≤ s p y/2) (checks : Checks c j)
    (x : ℝ) (hx : x ≤ R) (hi : 5/3 ≤ p.A x) :
    (s p x/2 - p.t x)*(17/100) <
      (c.slice j (p.A x)).residual (p.t x) (Z c p x) (p.T x) ∧
    0 < (c.slice j (p.A x)).residual (p.t x) (Z c p x) (p.T x) := by
  have hc : ∀ y < x, p.t y ≤ s p y/2 := fun y hy => cap y (hy.le.trans hx)
  have fx := restrict f hx
  have hd : p.A x ∈ Ico (5/3 : ℝ) 3 := ⟨hi, f.high x hx⟩
  have hw : Z c p x ≤ (c.slice j (p.A x)).width := by
    change p.W x-2*p.A x-c.B (p.A x) ≤ (14-4*p.A x)/5-c.B (p.A x)
    linarith only [fx.W_basic]
  exact (c.slice j (p.A x)).strict_rate (checks _ hd)
    (c.eqB _ (domain f x hx)) (c.eqQ _ hd)
    (f.post x hx) (f.input x hx) (cap x hx) (f.T_pos x hx)
    (dipole_above fx c hc) hw (joint fx c hc)

/-- The derivative within the upper branch has strictly positive forcing. -/
theorem inner_rate (hq : Projected p q R) (cap : ∀ y ≤ R, p.t y ≤ s p y/2)
    (checks : Checks c j) (x : ℝ) (hx : x < R) (hi : 5/3 ≤ p.A x) :
    ∃ d > damping p x * innerGap c j p q x,
      HasDerivWithinAt (innerGap c j p q) d (Ici x ∩ p.A ⁻¹' Ici (5/3)) x :=
  ⟨_, lt_add_of_pos_right _ (div_pos (inner_residual f c j cap checks x hx.le hi).2
    (f.posA x hx.le)), inner_derivative f c j hq x hx hi⟩

end KerrGaps.Sharp
