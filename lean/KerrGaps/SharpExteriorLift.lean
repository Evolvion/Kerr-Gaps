import KerrGaps.SharpExterior

/-!
# Differentiating the quartic increase at β=17/25

The low and high formulas have the same derivative at the transition.
No assumption on the direction of crossing is needed.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source Set Filter
open scoped Topology

def lift (β : ℝ) : ℝ := 63/10000+160*(max (β-17/25) 0)^4
def liftSlope (β : ℝ) : ℝ := 640*(max (β-17/25) 0)^3

theorem lift_low {β : ℝ} (hb : β ≤ 17/25) :
    lift β = 63/10000 ∧ liftSlope β = 0 := by
  simp [lift, liftSlope, max_eq_right (sub_nonpos.mpr hb)]

theorem lift_high {β : ℝ} (hb : 17/25 ≤ β) :
    lift β = Source.delta β ∧ liftSlope β = 640*(β-17/25)^3 := by
  simp [lift, liftSlope, Source.delta, max_eq_left (sub_nonneg.mpr hb)]

theorem delta_derivative (β : ℝ) : HasDerivAt Source.delta (640*(β-17/25)^3) β := by
  apply (((((hasDerivAt_id' β).sub_const (17/25)).fun_pow 4).const_mul 160).const_add
    (63/10000)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem lift_derivative (β : ℝ) : HasDerivAt lift (liftSlope β) β := by
  have left (h : β ≤ 17/25) : HasDerivWithinAt lift (liftSlope β) (Iic (17/25)) β := by
    rw [(lift_low h).2]
    exact (hasDerivWithinAt_const β _ (63/10000)).congr
      (fun _ hy => (lift_low hy).1) (lift_low h).1
  have right (h : 17/25 ≤ β) : HasDerivWithinAt lift (liftSlope β) (Ici (17/25)) β := by
    rw [(lift_high h).2]
    exact (delta_derivative β).hasDerivWithinAt.congr
      (fun _ hy => (lift_high hy).1) (lift_high h).1
  rcases lt_trichotomy β (17/25) with lt | eq | gt
  · exact (left lt.le).hasDerivAt (Iic_mem_nhds lt)
  · have h := (left eq.le).union (right eq.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · exact (right gt.le).hasDerivAt (Ici_mem_nhds gt)

def liftedLevel (p : Region.Path) (x : ℝ) : ℝ := lift (B (p.A x))

def liftedSource (p : Region.Path) (Ve He : ℝ → ℝ) (x : ℝ) : ℝ :=
  let A := p.A x
  let β := B A
  if β ≤ 17/25 then fixedSource .bare p Ve He (63/10000) x
  else V A/(288*(H A)^4*A) *
    (inner₀ β (ρ p x) (χ p x) (Ve A) (He A) + θ p x*inner₁ β (ρ p x) (χ p x) (Ve A) (He A))

variable {p : Region.Path} {b x : ℝ} {q Ve He : ℝ → ℝ}
  (f : Region.Flow p b) (hq : Projected p q b)
  (hx : x < b) (cap : p.t x ≤ V (p.A x)) (laws : Laws Ve He (p.A x))

include f hx cap

theorem dLift :
    D x (scale p x) (liftedLevel p) (liftSlope (B (p.A x))*(H (p.A x)*B (p.A x)*n (ρ p x))) :=
  (dB f hx cap).comp (lift_derivative _)

theorem lifted_cost (Ve He : ℝ → ℝ) :
    cost .bare (C (p.A x)) (ρ p x) (χ p x) (θ p x) (Ve (p.A x)) (He (p.A x))
      (liftedLevel p x) (liftSlope (B (p.A x))*(H (p.A x)*B (p.A x)*n (ρ p x))) /
      ((K (C (p.A x)))^2*scale p x) = liftedSource p Ve He x := by
  dsimp only [liftedSource, liftedLevel]
  split
  next h =>
    rw [(lift_low h).1, (lift_low h).2, zero_mul]
    exact fixed_cost f hx cap .bare Ve He (63/10000)
  next h =>
    have g := chart f hx cap
    have hh := g.hp
    have ha := f.posA x hx.le
    have hc : C (p.A x) = compact (B (p.A x)) := g.compact
    have hr : H (p.A x) = (1-B (p.A x))/(1+B (p.A x)) := g.ratio
    have hr' : 640*(B (p.A x)-17/25)^3*(H (p.A x)*B (p.A x)*n (ρ p x)) =
        (1-B (p.A x))/(1+B (p.A x))*(640*(B (p.A x)-17/25)^3)*B (p.A x)*n (ρ p x) := by
      rw [hr]
      ring
    obtain ⟨hl,hd⟩ := lift_high (le_of_not_ge h)
    rw [hl, hd, hr', ← g.ks, hc]
    dsimp only [cost]
    rw [varying_correction, ← hc]
    unfold scale C
    field_simp

include hq laws

theorem lifted_derivative :
    HasDerivWithinAt (gap .bare p q Ve He (liftedLevel p))
      (damping p x*gap .bare p q Ve He (liftedLevel p) x + liftedSource p Ve He x)
      (Ici x) x := by
  have d := derivative f hq hx cap laws .bare (dLift f hx cap)
  rw [lifted_cost f hx cap] at d
  exact d

omit f hx cap hq laws in
/-- At the ρ=1 face only the derivative correction survives. -/
theorem lifted_face (β X θ v h : ℝ) :
    inner₀ β 1 X v h + θ*inner₁ β 1 X v h =
      5*compact β*(640*(β-17/25)^3)*β*((1-β)/(1+β))*X^2*(v+θ*h) := by
  unfold inner₀ inner₁ correction
  ring

omit f hx cap hq laws in
theorem lifted_match {u : Matching.Surface} (tr : Trace p q Ve He b u) :
    gap .bare p q Ve He (liftedLevel p) b = u.Qp-u.bareLevel (lift (B u.A)) := by
  dsimp only [gap, physical, liftedLevel]
  rw [tr.Q, tr.A, tr.W, tr.T, tr.Vext, tr.Hext]
  rw [surface_bare tr.adm tr.hc, add_zero]

end KerrGaps.Sharp.Exterior
