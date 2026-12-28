import KerrGaps.RigidityMagneticBasis

/-!
# Magnetic tail identity

The source evaluated at vacuum is a quadratic in b-bG. After multiplying
by (1-(F/G)S)² the two apparent poles disappear. This gives a rate for S
on a bounded response interval even before imposing a far-field cutoff.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Filter Sharp Sharp.Exterior
open Bridge (vacuum_geometry)

variable {σ A t b : ℝ}

/-- The linear coefficient of the vacuum field expanded at bG. -/
def linear (A : ℝ) : ℝ := -5*A+2*V A

def phi (σ A b : ℝ) : ℝ :=
  σ*grow σ A*V A + linear A*(b-grow σ A) - (b-grow σ A)^2

theorem grow_deriv (hs : State σ) (ha : 1 < A) :
    HasDerivAt (grow σ) (-σ*grow σ A/V A) A := by
  have hv := V_pos ha
  apply (((hasDerivAt_id' A).const_mul (2+σ)).fun_sub
    ((V_deriv ha).const_mul (1+2*σ))).congr_deriv
  unfold grow
  rcases hs with rfl | rfl <;> field_simp <;> ring

theorem coeff_deriv (ha : 1 < A) :
    HasDerivAt coeff (D A/(V A)^2) A := by
  have hv := V_pos ha
  have hh := H_pos ha
  have hk : 1-2*C A = (H A)^2 := by unfold C; linarith only [(vacuum_geometry ha).idC]
  apply ((ratio_deriv (Legendre.C_range ha).2).comp A (C_deriv ha)).congr_deriv
  unfold K
  rw [hk]
  unfold C D
  field_simp

theorem D_deriv (ha : 1 < A) :
    HasDerivAt D (-linear A*D A/(V A)^2) A := by
  have hv := V_pos ha
  have h := V_deriv ha
  have hh := (hasDerivAt_id' A).fun_sub h
  apply (((hh.fun_pow 2).const_mul 5).fun_mul (h.fun_pow 5)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold linear D H
  field_simp
  ring

theorem axial_field (hs : State σ) (ha : 1 < A) (b t : ℝ) :
    (Law.axial σ (5+σ)).eval A t b =
      (phi σ A b + 4*σ*(V A-t)*b)/A := by
  rw [Law.axial_eq]
  congr 1
  unfold phi linear grow
  rcases hs with rfl | rfl
  · linear_combination 6 * V_square ha
  · linear_combination 4 * V_square ha

/-- S read along a projected path with arbitrary additional axial slope b. -/
def observed (σ : ℝ) (p : Region.Path) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  read σ (p.A x) (b x)

def speed (σ A t b : ℝ) : ℝ :=
  (V A-t)/A * (D A/(D A+coeff A*(b-grow σ A))^2) *
    (4*σ*b + 2*(1+t/V A)*(phi σ A b/V A))

private theorem chain (a v t b s B l d k : ℝ) (ha : 0 < a) (hv : 0 < v) :
    let da := (v^2-2*t^2)/a
    let y := s*B*v+l*(b-B)-(b-B)^2
    let dx := (y+4*s*(v-t)*b)/a-(-s*B/v)*da
    (dx*(d+k*(b-B))-(b-B)*((-l*d/v^2)*da +
      ((d/v^2)*da*(b-B)+k*dx)))/(d+k*(b-B))^2 =
    (v-t)/a*(d/(d+k*(b-B))^2)*(4*s*b+2*(1+t/v)*(y/v)) := by
  dsimp only
  field_simp
  ring

theorem observed_deriv {p : Region.Path} {f : ℝ → ℝ} {x : ℝ}
    (hs : State σ) (ha : 1 < p.A x) (hb : 0 ≤ f x)
    (da : HasDerivWithinAt p.A (Region.rateA (p.A x) (p.t x)/p.A x) (Ici x) x)
    (db : HasDerivWithinAt f ((Law.axial σ (5+σ)).eval (p.A x) (p.t x) (f x))
      (Ici x) x) :
    HasDerivWithinAt (observed σ p f) (speed σ (p.A x) (p.t x) (f x)) (Ici x) x := by
  have hn := denominator hs ha hb
  have dg := (grow_deriv hs ha).comp_hasDerivWithinAt x da
  have dd := (D_deriv ha).comp_hasDerivWithinAt x da
  have dk := (coeff_deriv ha).comp_hasDerivWithinAt x da
  rw [axial_field hs ha] at db
  have dx := db.fun_sub dg
  apply (dx.fun_div (dd.fun_add (dk.fun_mul dx)) hn.ne').congr_deriv
  simp only [Function.comp_apply, Region.rateA, ← V_square ha]
  exact chain _ _ _ _ σ _ _ _ _ (zero_lt_one.trans ha) (V_pos ha)

/-- Multiplying through by z² removes both denominators in the vacuum field. -/
def cleared (σ A S z : ℝ) : ℝ :=
  σ*grow σ A*z^2 + linear A*z*S*(D A/V A) - S^2*(D A/V A)*D A

theorem clear_phi (ha : 1 < A) {S z : ℝ} (hz : z*(b-grow σ A) = D A*S) :
    z^2*(phi σ A b/V A) = cleared σ A S z := by
  have hv := V_pos ha
  unfold phi cleared
  field_simp
  linear_combination (linear A*z-z*(b-grow σ A)-D A*S) * hz

theorem read_id (hs : State σ) (ha : 1 < A) (hb : 0 ≤ b) :
    1-coeff A*read σ A b = D A/(D A+coeff A*(b-grow σ A)) ∧
    (1-coeff A*read σ A b)*(b-grow σ A) = D A*read σ A b := by
  have hn := denominator hs ha hb
  unfold read
  generalize he : D A+coeff A*(b-grow σ A) = u at hn ⊢
  constructor <;> field_simp <;> subst u <;> ring

def reduced (σ A t S z : ℝ) : ℝ :=
  4*σ*z*(z*grow σ A + S*D A) + 2*(1+t/V A)*cleared σ A S z

private theorem scale_factor {v h s a b t d u y z : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hu : 0 < u) (hd : d = 5*h^2*v^5) (hz : z = d/u) :
    a*((v-t)/a*(d/u^2)*(4*s*b+2*(1+t/v)*(y/v)))*v^5*(5*h^2) =
    (v-t)*(4*s*z*(z*b) + 2*(1+t/v)*(z^2*(y/v))) := by
  rw [hz,hd]
  field_simp

theorem speed_eq (hs : State σ) (ha : 1 < A) (hb : 0 ≤ b) (t : ℝ) :
    A * speed σ A t b * (V A)^5 * (5*(H A)^2) =
    (V A-t)*reduced σ A t (read σ A b) (1-coeff A*read σ A b) := by
  obtain ⟨hz,hx⟩ := read_id hs ha hb
  have hh : (1-coeff A*read σ A b)*b =
      (1-coeff A*read σ A b)*grow σ A + read σ A b*D A := by linarith only [hx]
  unfold speed reduced
  rw [scale_factor (d := D A) (zero_lt_one.trans ha) (V_pos ha) (denominator hs ha hb) rfl hz,
    clear_phi ha hx, hh]

end KerrGaps.Rigidity.Magnetic
end
