import KerrGaps.SharpExteriorOrbit

/-!
# Quadrupole source identities in stellar time

For both constant levels we obtain the physical residual from the two
Legendre laws and the projected equations. The derivative of a variable
level contributes a separate term.
-/

noncomputable section
namespace KerrGaps.Sharp.Exterior

open Source Set Filter
open scoped Topology

def cost (j : Level) (C ρ X θ Ve He δ dz : ℝ) : ℝ :=
  C*(1-ρ)*multiplier j C*combined j C ρ X θ (δ*Ve) (δ*He) -
    5*(C*X)^2*dz*(Ve+ρ^2*θ*He)/288

theorem cost_eq (j : Level) (C ρ X θ Ve He δ dz : ℝ) :
    K C*sigma C ρ (C*X) θ + (ell C ρ (C*X) θ - 4*C*n ρ)*value j C ρ X θ Ve He δ -
      rate j C ρ X θ Ve He δ dz = cost j C ρ X θ Ve He δ dz :=
  extra_correction j C ρ X θ Ve He δ dz

theorem Chart.cost {A t W T v h C ρ X θ : ℝ} (g : Chart A t W T v h C ρ X θ)
    (j : Level) (q Ve He δ dz : ℝ) :
    let a := value j C ρ X θ Ve He δ
    let da := rate j C ρ X θ Ve He δ dz
    h*(Projection.LQ A t T W*q+Projection.SQ A t T W) - (da+4*C*n ρ*a)/(K C)^2 =
    h*Projection.LQ A t T W*(q-a/(K C)^2) + cost j C ρ X θ Ve He δ dz/(K C)^2 := by
  dsimp only
  rw [← cost_eq, ← g.source, ← g.damping, ← g.ks]
  have hp := g.hp
  field_simp
  ring

def gap (j : Level) (p : Region.Path) (q Ve He z : ℝ → ℝ) (x : ℝ) : ℝ :=
  q x - physical j (p.A x) (p.W x) (p.T x) (Ve (p.A x)) (He (p.A x)) (z x)

/-- Residual after dividing by A, including the factor V-t. -/
def fixedSource (j : Level) (p : Region.Path) (Ve He : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  let A := p.A x
  let c := compact (B A)
  (V A-p.t x)*multiplier j c/((H A)^4*A) *
    combined j c (ρ p x) (χ p x) (θ p x) (δ*Ve A) (δ*He A)

variable {p : Region.Path} {b x : ℝ} {q Ve He z : ℝ → ℝ} {dz : ℝ}
  (f : Region.Flow p b) (hq : Projected p q b)
  (hx : x < b) (cap : p.t x ≤ V (p.A x)) (laws : Laws Ve He (p.A x))

include f hx cap

theorem physical_value (j : Level) (v h δ : ℝ) :
    physical j (p.A x) (p.W x) (p.T x) v h δ =
      value j (C (p.A x)) (ρ p x) (χ p x) (θ p x) v h δ/(K (C (p.A x)))^2 := by
  have g := chart f hx cap
  rw [← normalized_eq j (f.low x hx.le)]
  dsimp only [normalized]
  rw [g.U, g.y]
  rfl

theorem fixed_cost (j : Level) (Ve He : ℝ → ℝ) (δ : ℝ) :
    cost j (C (p.A x)) (ρ p x) (χ p x) (θ p x) (Ve (p.A x)) (He (p.A x)) δ 0 /
      ((K (C (p.A x)))^2*scale p x) = fixedSource j p Ve He δ x := by
  have g := chart f hx cap
  have hv := g.geom.pos
  have hh := g.hp
  have ha := f.posA x hx.le
  have he : C (p.A x)*(1-ρ p x) = H (p.A x)*(V (p.A x)-p.t x) := by
    unfold ρ Region.rho C
    field_simp
  unfold cost fixedSource scale B
  dsimp only
  rw [he, ← g.compact, ← g.ks]
  field_simp
  ring

include hq laws

theorem derivative (j : Level) (hz : D x (scale p x) z dz) :
    HasDerivWithinAt (gap j p q Ve He z)
      (damping p x*gap j p q Ve He z x +
        cost j (C (p.A x)) (ρ p x) (χ p x) (θ p x) (Ve (p.A x)) (He (p.A x)) (z x) dz /
          ((K (C (p.A x)))^2*scale p x)) (Ici x) x := by
  have g := chart f hx cap
  have d := ((weighted f hx (hq x hx)).sub (dNormalized f hx cap laws hz j)).right
  refine (d.congr_deriv ?_).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  · rw [g.cost, gap, physical_value f hx cap]
    have hh := g.hp
    have ha := f.posA x hx.le
    have hk := g.kp
    unfold damping scale
    change _ = Projection.LQ (p.A x) (p.t x) (p.T x) (p.W x) / _ * _ + _
    field_simp
  · have hb : ∀ᶠ u in 𝓝[≥] x, u < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
    filter_upwards [hb] with u hu
    unfold gap
    rw [normalized_eq _ (f.low u hu.le)]

theorem fixed_derivative (j : Level) (δ : ℝ) :
    HasDerivWithinAt (gap j p q Ve He (fun _ => δ))
      (damping p x*gap j p q Ve He (fun _ => δ) x + fixedSource j p Ve He δ x)
      (Ici x) x := by
  have d := derivative f hq hx cap laws j (D.const δ)
  rw [fixed_cost f hx cap] at d
  exact d

theorem bare_derivative (δ : ℝ) :
    HasDerivWithinAt (outerGap p q Ve He δ)
      (damping p x*outerGap p q Ve He δ x + fixedSource .bare p Ve He δ x) (Ici x) x := by
  have he : gap .bare p q Ve He (fun _ => δ) = outerGap p q Ve He δ := by
    funext y
    simp only [gap, physical, add_zero, outerGap]
  rw [← he]
  exact fixed_derivative f hq hx cap laws .bare δ

omit hq laws in
/-- Bare and joint levels share the vacuum zero at t=V. -/
theorem fixed_sign (j : Level) (Ve He : ℝ → ℝ) (δ : ℝ)
    (hp : 0 < combined j (compact (B (p.A x))) (ρ p x) (χ p x) (θ p x)
      (δ*Ve (p.A x)) (δ*He (p.A x))) :
    0 ≤ fixedSource j p Ve He δ x ∧
    (p.t x < V (p.A x) → 0 < fixedSource j p Ve He δ x) := by
  have g := chart f hx cap
  have hc : 0 < compact (B (p.A x)) := g.compact ▸ g.cp
  have hm : 0 < multiplier j (compact (B (p.A x))) := by
    cases j <;> unfold multiplier <;> positivity
  have hd := mul_pos (pow_pos g.hp 4) (f.posA x hx.le)
  exact ⟨mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr cap) hm.le) hd.le) hp.le,
    fun h => mul_pos (div_pos (mul_pos (sub_pos.mpr h) hm) hd) hp⟩

omit hx cap laws in
theorem outer_source (δ : ℝ)
    (vac : ∀ y < b, p.A y ≤ 5/3 → p.t y ≤ V (p.A y))
    (leg : ∀ y < b, p.A y ≤ 5/3 → Laws Ve He (p.A y))
    (pos : ∀ y < b, p.A y ≤ 5/3 →
      0 < combined .bare (compact (B (p.A y))) (ρ p y) (χ p y) (θ p y)
        (δ*Ve (p.A y)) (δ*He (p.A y))) :
    OuterSource p q Ve He δ b := by
  intro y hy ha
  have h := vac y hy ha
  have s := fixed_sign f hy h .bare Ve He δ (pos y hy ha)
  exact ⟨_, s.1, s.2, bare_derivative f hq hy h (leg y hy ha) δ⟩

omit f hq hx cap laws in
theorem joint_match {u : Matching.Surface} (tr : Trace p q Ve He b u) (δ : ℝ) :
    gap .joint p q Ve He (fun _ => δ) b = u.Qp-u.jointLevel δ := by
  unfold gap
  rw [tr.Q, tr.A, tr.W, tr.T, tr.Vext, tr.Hext]
  dsimp only [physical]
  rw [surface_bare tr.adm tr.hc, surface_tide tr.adm tr.hc]
  rfl

end KerrGaps.Sharp.Exterior
