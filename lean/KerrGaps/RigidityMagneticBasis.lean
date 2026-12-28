import KerrGaps.RigidityBridgeTail
import KerrGaps.RigidityEndpoint

/-!
# Magnetic quadrupoles in the far exterior

For ℓ=2 the growing solution is G=x³(1-2/x), x=1/c. The Wronskian
fixes the ratio F/G by one scalar quadrature. Its explicit primitive
will avoid assumptions about derivatives of asymptotic expansions.
The response throughout this module is the signed S in G-SF.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Filter Sharp Sharp.Exterior
open Bridge (vacuum_geometry)
open scoped Topology

/-- Ratio of the normalized decaying and growing solutions, c=1/x. -/
def ratio (c : ℝ) : ℝ :=
  5*c^3/12 + 5*c^2/8 + 15*c/16 + 5*Real.log (1-2*c)/8 + 5/32*(1/(1-2*c)-1)

theorem ratio_zero : ratio 0 = 0 := by norm_num [ratio]

theorem ratio_deriv {c : ℝ} (hc : c < 1/2) :
    HasDerivAt ratio (5*c^4/(1-2*c)^2) c := by
  have hp : 0 < 1-2*c := by linarith
  have h := hasDerivAt_id' c
  have hk := (h.const_mul 2).const_sub 1
  have hl := (hk.log hp.ne').const_mul 5
  have hg := ((((h.fun_pow 3).const_mul 5).div_const 12).fun_add
    (((h.fun_pow 2).const_mul 5).div_const 8)).fun_add ((h.const_mul 15).div_const 16)
  have hi := (((hasDerivAt_const c (1:ℝ)).fun_div hk hp.ne').sub_const 1).const_mul (5/32)
  apply ((hg.fun_add (hl.div_const 8)).fun_add hi).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize he : 1-2*c = k at hp ⊢
  field_simp
  subst k
  ring

private theorem from_zero {c : ℝ} {f d : ℝ → ℝ} (hc : 0 < c)
    (hz : f 0 = 0) (hd : ∀ x ∈ Icc 0 c, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Ioo 0 c, 0 < d x) : 0 < f c := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f d hc
    (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have hs := hp x hx
  rw [he, hz, sub_zero, sub_zero] at hs
  exact (div_pos_iff_of_pos_right hc).mp hs

/-- Both upper bounds are useful. The second keeps the irrotational
decaying slope strictly negative even well inside the far tail. -/
theorem ratio_bounds {c : ℝ} (hc : 0 < c) (hu : c < 1/2) :
    c^5 < ratio c ∧ ratio c < c^5/(1-2*c)^2 ∧ ratio c < 5*c^5/(1-2*c) := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 c) := ratio_deriv (hx.2.trans_lt hu)
  have hh (x : ℝ) (hx : x ∈ Icc 0 c) : 0 < 1-2*x := by linarith only [hx.2, hu]
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_, sub_pos.mp ?_⟩
  · apply from_zero (f := fun z => ratio z-z^5) (d := fun z => 5*z^4/(1-2*z)^2-5*z^4)
      hc (by simp [ratio_zero])
    · intro x hx
      convert (hd x hx).fun_sub ((hasDerivAt_id' x).fun_pow 5) using 1
      simp
    · intro x hx
      have hp := hh x (Ioo_subset_Icc_self hx)
      have hx' := hx.1
      apply sub_pos.mpr
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [mul_pos (pow_pos hx' 5) (show 0 < 1-x by linarith only [hx.2, hu])]
  · apply from_zero (f := fun z => z^5/(1-2*z)^2-ratio z)
      (d := fun z => 4*z^5/(1-2*z)^3) hc (by simp [ratio_zero])
    · intro x hx
      have hp := hh x hx
      have h := hasDerivAt_id' x
      have hk := ((h.const_mul 2).const_sub 1).fun_pow 2
      apply (((h.fun_pow 5).fun_div hk (pow_ne_zero _ hp.ne')).fun_sub (hd x hx)).congr_deriv
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
    · intro x hx
      exact div_pos (mul_pos (by norm_num) (pow_pos hx.1 _))
        (pow_pos (hh x (Ioo_subset_Icc_self hx)) _)
  · apply from_zero (f := fun z => 5*z^5/(1-2*z)-ratio z)
      (d := fun z => 20*z^4/(1-2*z)) hc (by simp [ratio_zero])
    · intro x hx
      have hp := hh x hx
      have h := hasDerivAt_id' x
      have hk := (h.const_mul 2).const_sub 1
      apply ((((h.fun_pow 5).const_mul 5).fun_div hk hp.ne').fun_sub (hd x hx)).congr_deriv
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      generalize he : 1-2*x = k at hp ⊢
      field_simp
      subst k
      ring
    · intro x hx
      exact div_pos (mul_pos (by norm_num) (pow_pos hx.1 _)) (hh x (Ioo_subset_Icc_self hx))

/-- The two projected laws, with n=6 and n=4 respectively. -/
def State (σ : ℝ) : Prop := σ = 1 ∨ σ = -1

def grow (σ A : ℝ) : ℝ := (2+σ)*A-(1+2*σ)*V A
def D (A : ℝ) : ℝ := 5*(H A)^2*(V A)^5
def coeff (A : ℝ) : ℝ := ratio (C A)
def G (A : ℝ) : ℝ := (H A)^2/(C A)^3
def F (A : ℝ) : ℝ := G A*coeff A
def decay (σ A : ℝ) : ℝ := grow σ A-D A/coeff A

/-- S from the exterior logarithmic slope. -/
def read (σ A b : ℝ) : ℝ := (b-grow σ A)/(D A+coeff A*(b-grow σ A))

variable {σ A b : ℝ}

theorem growth_plus (A : ℝ) : grow 1 A = 3*H A := by unfold grow H; ring

theorem growth_minus (A : ℝ) : grow (-1) A = A+V A := by unfold grow; ring

theorem coeff_bounds (ha : 1 < A) :
    0 < coeff A ∧ coeff A < H A*(V A)^5 ∧ coeff A < 5*(H A)^3*(V A)^5 := by
  have g := vacuum_geometry ha
  have hh := g.posH
  have hk : 1-2*C A = (H A)^2 := by unfold C; linarith only [g.idC]
  obtain ⟨l,r⟩ := Legendre.C_range ha
  obtain ⟨hp,hu,hv⟩ := ratio_bounds l r
  rw [hk] at hu hv
  refine ⟨(pow_pos l 5).trans hp, hu.trans_eq ?_, hv.trans_eq ?_⟩ <;>
    unfold C <;> field_simp

theorem grow_pos (hs : State σ) (ha : 1 < A) : 0 < grow σ A := by
  rcases hs with rfl | rfl
  · rw [growth_plus]
    exact mul_pos (by norm_num) (H_pos ha)
  · rw [growth_minus]
    exact add_pos (zero_lt_one.trans ha) (V_pos ha)

theorem D_pos (ha : 1 < A) : 0 < D A :=
  mul_pos (mul_pos (by norm_num) (pow_pos (H_pos ha) _)) (pow_pos (V_pos ha) _)

theorem growth_gap (hs : State σ) (ha : 1 < A) : coeff A*grow σ A < D A := by
  have g := vacuum_geometry ha
  have hh := g.posH
  have hv := g.pos
  rcases hs with rfl | rfl
  · rw [growth_plus]
    unfold D
    linarith only [mul_lt_mul_of_pos_right (coeff_bounds ha).2.1 hh,
      mul_pos (pow_pos hh 2) (pow_pos hv 5)]
  · rw [growth_minus]
    have hi : H A*(A+V A) = 1 := by unfold H; linarith only [g.vac]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (coeff_bounds ha).2.2 (add_pos g.posA hv))
    unfold D
    linear_combination (5*(H A)^2*(V A)^5) * hi

theorem decay_neg (hs : State σ) (ha : 1 < A) : decay σ A < 0 :=
  sub_neg.mpr ((lt_div_iff₀ (coeff_bounds ha).1).mpr
    (by rw [mul_comm]; exact growth_gap hs ha))

theorem denominator (hs : State σ) (ha : 1 < A) (hb : 0 ≤ b) :
    0 < D A+coeff A*(b-grow σ A) := by
  linarith only [growth_gap hs ha, mul_nonneg (coeff_bounds ha).1.le hb]

def basis (hs : State σ) (ha : 1 < A) : MagneticBasis :=
  ⟨G A,F A,grow σ A,decay σ A,decay_neg hs ha⟩

theorem G_pos (ha : 1 < A) : 0 < G A :=
  div_pos (pow_pos (H_pos ha) _) (pow_pos (Legendre.C_range ha).1 _)

theorem F_pos (ha : 1 < A) : 0 < F A := mul_pos (G_pos ha) (coeff_bounds ha).1

theorem basis_value (hs : State σ) (ha : 1 < A) (b : ℝ) :
    (basis hs ha).value b = read σ A b := by
  have hg := G_pos ha
  have hf := (coeff_bounds ha).1
  dsimp only [MagneticBasis.value, basis, Vacuum.readout, F, decay, read]
  rw [show b-(grow σ A-D A/coeff A) = (D A+coeff A*(b-grow σ A))/coeff A by
    field_simp; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring_nf
  field_simp

end KerrGaps.Rigidity.Magnetic
end
