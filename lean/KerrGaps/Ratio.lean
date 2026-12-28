import KerrGaps.Coupling
import KerrGaps.Inertia

/-!
# Sharp tide to inertia comparison at the uniform join

The vacuum variables H, V and c obey the Schwarzschild identities at
an arbitrary interior sphere. The quantity U is the electric vacuum
primitive. The join proof uses the actual joint barrier, including its
strict deficit, even if a given star crosses the join more than once.
-/

noncomputable section
namespace KerrGaps.Ratio

open Set
open KerrGaps.Matching (dipoleInertia)

variable {A V H c U T b B B₀ Z : ℝ}

/-- The auxiliary compactness and redshift belong to the vacuum solution. -/
structure Geometry (A V H c : ℝ) : Prop where
  low : 1 < A
  pos : 0 < V
  vac : V^2 = A^2 - 1
  red : H = A - V
  comp : c = H*V

namespace Geometry

variable (g : Geometry A V H c)
include g

theorem posA : 0 < A := zero_lt_one.trans g.low

theorem posH : 0 < H := by
  rw [g.red]
  nlinarith only [g.low, g.pos, g.vac]

theorem ltH : H < 1 := by
  rw [g.red]
  nlinarith only [g.low, g.pos, g.vac]

theorem posC : 0 < c := g.comp.symm ▸ mul_pos g.posH g.pos

theorem idA : 2*A*H = 1 + H^2 := by
  rw [g.red]
  linarith only [g.vac]

theorem idC : c = (1-H^2)/2 := by
  rw [g.comp, g.red]
  linarith only [g.vac]

theorem idAH : A*H = 1-c := by linarith only [g.idC, g.idA]

theorem outer (ha : A ≤ 5/3) : 1/3 ≤ H ∧ c ≤ 4/9 ∧ 5*V ≤ 4*A := by
  have hv : V ≤ 4/3 := by nlinarith only [ha, g.low, g.vac]
  have hh : 1/3 ≤ H := by
    have h : H*(A+V) = 1 := by rw [g.red]; linarith only [g.vac]
    linarith only [h, mul_nonneg g.posH.le (show 0 ≤ 3-(A+V) by linarith)]
  exact ⟨hh, by nlinarith only [g.idC, hh], by linarith only [hh, ha, g.red]⟩

theorem join (ha : A = 5/3) : V = 4/3 ∧ H = 1/3 ∧ c = 4/9 := by
  have hv : V = 4/3 := by nlinarith only [g.vac, g.pos, ha]
  exact ⟨hv, by linarith only [hv, ha, g.red], by rw [g.comp, g.red, ha, hv]; norm_num⟩

theorem surface (ht : V ≤ (A+1)/2) : A ≤ 5/3 := by
  nlinarith only [ht, g.vac, g.pos, g.low]

end Geometry

/-- Two scalar inequalities suffice for the vacuum primitive. -/
structure Kernel (A V U : ℝ) : Prop where
  lower : V^5 ≤ 5*A*U
  upper : 4*A*U < V^5

theorem Kernel.pos (k : Kernel A V U) (ha : 0 < A) (hv : 0 < V) : 0 < U :=
  pos_of_mul_pos_right ((pow_pos hv 5).trans_le k.lower) (by positivity)

theorem Kernel.den (k : Kernel A V U) (ha : 0 < A) (hv : 0 < V) (ht : 0 < T) :
    0 < V^5 - U*(4*A-T/V^2) := by
  have hu := k.pos ha hv
  linarith only [k.upper, mul_pos hu (show 0 < T/V^2 by positivity)]

def tide (A V U T : ℝ) : ℝ := (4*A-T/V^2) / (15*(V^5-U*(4*A-T/V^2)))

def joinL (U : ℝ) : ℝ := tide (5/3) (4/3) U (64/9)
def joinI (B : ℝ) : ℝ := dipoleInertia (5/3) B (1/3)
def sharp (B U : ℝ) : ℝ := joinL U / joinI B ^ 2

theorem joinI_formula (hb : 0 < b) :
    joinI b = (729/128)*((b+2)/(b+3)) := by
  unfold joinI dipoleInertia
  rw [show b + 2*(5/3) - 1/3 = b+3 by ring]
  field_simp
  ring

theorem joinI_gt_four (h₀ : 0 < B₀) (hroot : B₀^2 + 5*B₀ = 2) (hb : B₀ ≤ B) :
    4 < joinI B := by
  have hlo : 9/25 < B₀ := by
    by_contra hn
    have h := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ 9/25+B₀ by positivity)
    linarith only [h, hroot, le_of_not_gt hn]
  have hB := h₀.trans_le hb
  rw [joinI_formula hB]
  field_simp
  linarith only [hlo, hb]

/-- At V = 4/3, the primitive is 25/162 + (3/8) log 3. -/
theorem joinL_formula (l : ℝ) (hu : U = 25/162 + 3*l/8) :
    joinL U = 72/(5*(308-81*l)) := by
  unfold joinL tide
  rw [hu, ← mul_div_mul_left _ _ (by norm_num : (27:ℝ) ≠ 0)]
  congr 1 <;> ring

theorem joinL_pos (k : Kernel (5/3) (4/3) U) : 0 < joinL U :=
  div_pos (by norm_num) (mul_pos (by norm_num)
    (k.den (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 64/9)))

theorem sharp_bounds (h₀ : 0 < B₀) (hroot : B₀^2 + 5*B₀ = 2) (hb : B₀ ≤ B)
    {l : ℝ} (hu : U = 25/162 + 3*l/8) (hl : l < 10/9) :
    0 < sharp B U ∧ sharp B U < 1/240 := by
  have hi := joinI_gt_four h₀ hroot hb
  have hd : 0 < 5*(308-81*l) := by linarith only [hl]
  have hp : 0 < joinL U := by rw [joinL_formula l hu]; positivity
  have hb' : joinL U < 1/15 := by
    rw [joinL_formula l hu]
    exact (div_lt_iff₀ hd).mpr (by linarith only [hl])
  have hi' : 0 < joinI B := by linarith
  exact ⟨div_pos hp (by positivity), (div_lt_iff₀ (by positivity : 0 < joinI B^2)).mpr
    (by nlinarith only [hi, hb'])⟩

/-- The tangent estimate for the squared inertia is an exact quadratic
remainder in b-B after positive denominators are cleared. -/
theorem inertia_tangent (hB : 0 < B) (hz : 0 < Z) :
    joinI (B+Z)^2 ≤ (1+2*Z/((B+2)*(B+3)))*joinI B^2 := by
  rw [joinI_formula (add_pos hB hz), joinI_formula hB]
  have h : 0 ≤ Z^2*(2*B^2+2*B*Z+9*B+4*Z+9) := by positivity
  field_simp
  linarith only [h]

theorem inertia_gain (h₀ : 0 < B₀) (hroot : B₀^2 + 5*B₀ = 2) (hb : B₀ ≤ B)
    (hz : 0 < Z) : joinI (B+Z)^2 ≤ (1+Z/4)*joinI B^2 := by
  have hB := h₀.trans_le hb
  have hd : 8 ≤ (B+2)*(B+3) := by
    linarith only [hroot, mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ B+B₀+5 by positivity)]
  have he : 2*Z/((B+2)*(B+3)) ≤ Z/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hd hz.le]
  exact (inertia_tangent hB hz).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right he _) (sq_nonneg _))

/-- The numerator gains linearly in the tidal deficit and the denominator
only decreases, since the primitive is positive. -/
theorem tide_gain (k : Kernel (5/3) (4/3) U) (ht : 0 < T) (hz : 0 < Z)
    (hd : ((64/9:ℝ)^2)*Z/24 < 64/9-T) :
    (1+4*Z/9)*joinL U < tide (5/3) (4/3) U T := by
  have hU := k.pos (by norm_num) (by norm_num)
  have hc : T < 64/9 := by linarith only [hz, hd]
  have hl := k.den (by norm_num) (by norm_num) ht
  have hu := k.den (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 64/9)
  unfold joinL tide
  rw [← mul_div_assoc]
  apply lt_of_lt_of_le (b := (4*(5/3)-T/(4/3)^2) /
    (15*((4/3)^5-U*(4*(5/3)-(64/9)/(4/3)^2))))
  · exact div_lt_div_of_pos_right (by ring_nf; linarith only [hd]) (by positivity)
  · exact div_le_div_of_nonneg_left (by ring_nf; linarith only [hc]) (by positivity)
      (by ring_nf; linarith only [mul_pos hU (sub_pos.mpr hc)])

theorem join_gap (h₀ : 0 < B₀) (hroot : B₀^2 + 5*B₀ = 2) (hb : B₀ ≤ B)
    (k : Kernel (5/3) (4/3) U) (ht : 0 < T) (hz : 0 < b-B)
    (hd : ((64/9:ℝ)^2)*(b-B)/24 < 64/9-T) :
    sharp B U * joinI b^2 < tide (5/3) (4/3) U T := by
  have hi : 0 < joinI B := by linarith only [joinI_gt_four h₀ hroot hb]
  have hL := joinL_pos k
  have hq : 0 < sharp B U := div_pos hL (pow_pos hi _)
  have he := inertia_gain h₀ hroot hb hz
  rw [add_sub_cancel] at he
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he hq.le)
  rw [show sharp B U * ((1+(b-B)/4)*joinI B^2) = (1+(b-B)/4)*joinL U by
    unfold sharp
    field_simp]
  exact (mul_lt_mul_of_pos_right (by linarith only [hz]) hL).trans (tide_gain k ht hz hd)

/-- Evaluation of the full interior comparison at every crossing of A=5/3. -/
theorem crossing {R r : ℝ} (y : Coupling.Star R) (hr : r ∈ Ioc 0 R)
    (hs : y.s r = 8/3) (k : Kernel (5/3) (4/3) U) :
    sharp (y.B r) U * joinI (y.b r)^2 < tide (5/3) (4/3) U (y.T r) := by
  obtain ⟨hz, _, _, h₁, h₂⟩ := Coupling.coupling y hr
  have hd := h₂.trans h₁
  rw [hs, show ((8/3:ℝ)^2) = 64/9 by norm_num] at hd
  exact join_gap y.root_pos y.root (y.reference r hr).1 k (y.bounds r hr).2.2.2.2.1 hz hd

end KerrGaps.Ratio
end
