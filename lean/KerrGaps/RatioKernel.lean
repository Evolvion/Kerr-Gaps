import KerrGaps.Ratio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The electric vacuum primitive

The closed expression has the required zero value and derivative.
Comparison with V⁵/A gives both inequalities used in the ratio proof.
-/

noncomputable section
namespace KerrGaps.Ratio

open Set

def root (v : ℝ) : ℝ := Real.sqrt (1+v^2)

def primitive (v : ℝ) : ℝ :=
  (v*root v*(2*v^2-3) + 3*Real.log (v+root v))/8

theorem root_pos (v : ℝ) : 0 < root v := by unfold root; positivity

theorem root_sq (v : ℝ) : root v ^ 2 = 1+v^2 := Real.sq_sqrt (by positivity)

theorem root_derivative (v : ℝ) : HasDerivAt root (v/root v) v := by
  have hd := (((hasDerivAt_id' v).fun_pow 2).const_add 1).sqrt
    (show (1+v^2:ℝ) ≠ 0 by positivity)
  unfold root
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem primitive_zero : primitive 0 = 0 := by norm_num [primitive, root]

theorem primitive_derivative {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt primitive (v^4/root v) v := by
  have ha := root_pos v
  have hi := hasDerivAt_id' v
  have hr := root_derivative v
  have hl : HasDerivAt (fun x => Real.log (x+root x)) (1/root v) v := by
    convert (hi.fun_add hr).log (by exact (add_pos_of_nonneg_of_pos hv ha).ne') using 1
    field_simp
    ring
  have hp := (hi.fun_mul hr).fun_mul (((hi.fun_pow 2).const_mul 2).sub_const 3)
  unfold primitive
  convert (hp.fun_add (hl.const_mul 3)).div_const 8 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linear_combination (3-6*v^2) * root_sq v

private def gap (m v : ℝ) : ℝ := v^5/root v - m*primitive v

private theorem gap_derivative (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (gap m) (v^4*((5-m)*root v^2-v^2)/root v^3) v := by
  have ha := root_pos v
  have hd := ((hasDerivAt_id' v).fun_pow 5).fun_div (root_derivative v) ha.ne'
  unfold gap
  convert hd.fun_sub ((primitive_derivative hv).const_mul m) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

private theorem gap_slope (m : ℝ) {V : ℝ} (hv : 0 < V) :
    ∃ v ∈ Ioo 0 V, v^4*((5-m)*root v^2-v^2)/root v^3 = gap m V / V := by
  obtain ⟨v, h, hd⟩ := exists_hasDerivAt_eq_slope (gap m)
    (fun u => u^4*((5-m)*root u^2-u^2)/root u^3) hv
    (fun _ hx => (gap_derivative m hx.1).continuousAt.continuousWithinAt)
    (fun _ hx => gap_derivative m hx.1.le)
  exact ⟨v, h, by simpa [gap, primitive_zero] using hd⟩

theorem primitive_kernel {V : ℝ} (hv : 0 < V) : Kernel (root V) V (primitive V) := by
  have ha := root_pos V
  constructor
  · obtain ⟨v, ⟨hp, _⟩, h⟩ := gap_slope 5 hv
    have hn : gap 5 V / V < 0 := by
      rw [← h]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hp _)
        (by linarith only [sq_pos_of_pos hp])) (pow_pos (root_pos v) _)
    have hg : gap 5 V < 0 := by linarith only [(div_lt_iff₀ hv).mp hn]
    unfold gap at hg
    linarith only [(div_lt_iff₀ ha).mp (sub_neg.mp hg)]
  · obtain ⟨v, ⟨hp, _⟩, h⟩ := gap_slope 4 hv
    have hs : 0 < gap 4 V / V := by
      rw [← h, root_sq]
      exact div_pos (mul_pos (pow_pos hp _) (by linarith)) (pow_pos (root_pos v) _)
    have hg := (div_pos_iff_of_pos_right hv).mp hs
    unfold gap at hg
    linarith only [(lt_div_iff₀ ha).mp (sub_pos.mp hg)]

theorem Geometry.root_eq {A V H c : ℝ} (g : Geometry A V H c) : root V = A := by
  nlinarith only [root_pos V, g.posA, root_sq V, g.vac]

theorem Geometry.kernel {A V H c : ℝ} (g : Geometry A V H c) :
    Kernel A V (primitive V) := g.root_eq ▸ primitive_kernel g.pos

theorem join_primitive : primitive (4/3) = 25/162 + 3*Real.log 3/8 := by
  have ha : root (4/3) = 5/3 := by
    nlinarith only [root_pos (4/3), root_sq (4/3)]
  unfold primitive
  rw [ha, show (4/3:ℝ)+5/3 = 3 by norm_num]
  ring

theorem log_three : Real.log 3 < 10/9 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 10/9) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The uniform ratio is now expressed using only the join dipole value. -/
def target (B : ℝ) : ℝ := sharp B (primitive (4/3))

theorem target_formula (B : ℝ) :
    target B = (72/(5*(308-81*Real.log 3)))/joinI B ^ 2 := by
  unfold target sharp
  rw [joinL_formula _ join_primitive]

theorem target_bounds {B B₀ : ℝ} (h₀ : 0 < B₀) (hroot : B₀^2 + 5*B₀ = 2)
    (hb : B₀ ≤ B) : 0 < target B ∧ target B < 1/240 :=
  sharp_bounds h₀ hroot hb join_primitive log_three

end KerrGaps.Ratio
end
