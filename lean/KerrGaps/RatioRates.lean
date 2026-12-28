import KerrGaps.Ratio

/-!
# Outer comparison of the divided rates

These expressions are defined even at t = V. The inertia estimate uses
x = 1 - 2 c³ i. At fixed H, the divided rate at t = V is affine in x.
The bound at t = 0 follows from the same estimate and a positive term.
-/

noncomputable section
namespace KerrGaps.Ratio

open KerrGaps.Matching (dipoleInertia)

variable {A V H c U T b t L q i y : ℝ}

def residue (H b : ℝ) : ℝ := 3*H^2/(1+b*H)
def partialI (H c b : ℝ) : ℝ := 3*H^3/(2*c^3*(1+b*H)^2)
def phi (A V b : ℝ) : ℝ := 2+(A-4*V)*b-b^2

def rateI (A V H c b t : ℝ) : ℝ :=
  partialI H c b * (4*b+2*(V+t)/V^2*phi A V b)

def rateL (A V U L y t : ℝ) : ℝ :=
  (V+t)*((1+15*L*U)^2/(15*V^7))*(y^2*(V^2/t^2+2)-4-2*A*y)

theorem inertia_formula (g : Geometry A V H c) (hb : 0 < b) :
    dipoleInertia A b H = (1-residue H b)/(2*c^3) := by
  have hh := g.posH
  have hc := g.posC
  have hd : 0 < b+2*A-H := by linarith only [g.red, g.posA, g.pos, hb]
  unfold dipoleInertia residue
  rw [← g.idC]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  field_simp
  linear_combination 3*H * g.idA

theorem residue_eq (g : Geometry A V H c) (hb : 0 < b) :
    residue H b = 1-2*c^3*dipoleInertia A b H := by
  have hc := g.posC
  rw [inertia_formula g hb]
  field_simp
  ring

theorem partialI_pos (hh : 0 < H) (hc : 0 < c) (hb : 0 < b) :
    0 < partialI H c b := by unfold partialI; positivity

theorem partialI_bound (hh : 0 < H) (hc : 0 < c) (hb : 0 < b) :
    c^3*partialI H c b*b ≤ (3*H^2-residue H b)/2 := by
  unfold partialI residue
  field_simp
  linarith only [sq_nonneg (H*b)]

theorem vacuum_rateI (g : Geometry A V H c) (hb : 0 < b) :
    c^3*rateI A V H c b V =
      4*((1+2*H^2)*residue H b-3*H^2)/(1-H^2) := by
  have hh := g.posH
  have hc := g.posC
  have hf : 0 < 1-H^2 := by linarith only [g.idC, hc]
  have ha : A = (1+H^2)/(2*H) :=
    (eq_div_iff (by positivity)).mpr (by linarith only [g.idA])
  have hv : V = (1-H^2)/(2*H) :=
    (eq_div_iff (by positivity)).mpr (by linarith only [g.comp, g.idC])
  unfold rateI partialI phi residue
  rw [ha, hv]
  field_simp
  ring

theorem vacuum_at_four (g : Geometry A V H c) (hb : 0 < b)
    (hi : dipoleInertia A b H = 4) :
    c^3*rateI A V H c b V = 4*H^4*(3-2*H^2) := by
  have hf : 0 < 1-H^2 := by linarith only [g.idC, g.posC]
  rw [vacuum_rateI g hb, residue_eq g hb, hi, g.idC]
  field_simp
  ring

/-- At every slope above the black-hole readout the vacuum endpoint
saves at least four times the deficit in the residue. -/
theorem vacuum_bound (g : Geometry A V H c) (hb : 0 < b)
    (hi : 4 ≤ dipoleInertia A b H) :
    c^3*rateI A V H c b V + 4*(1-8*c^3-residue H b) ≤ 4*H^4*(3-2*H^2) := by
  have hc := g.posC
  have hf : 0 < 1-H^2 := by linarith only [g.idC, hc]
  have he : 0 ≤ 1-8*c^3-residue H b := by
    rw [residue_eq g hb]
    linarith only [mul_nonneg (pow_pos hc 3).le (sub_nonneg.mpr hi)]
  rw [vacuum_rateI g hb, ← le_sub_iff_add_le]
  apply (div_le_iff₀ hf).mpr
  have hn := mul_nonneg (sq_nonneg H) he
  rw [g.idC] at hn ⊢
  linarith only [hn]

theorem zero_rateI (hv : 0 < V) (A H c b : ℝ) :
    rateI A V H c b 0 = rateI A V H c b V / 2 + 2*partialI H c b*b := by
  unfold rateI
  field_simp
  ring

theorem zero_bound (g : Geometry A V H c) (hb : 0 < b)
    (hi : 4 ≤ dipoleInertia A b H) :
    c^3*rateI A V H c b 0 ≤ 4*H^4*(3-2*H^2) := by
  have hv := vacuum_bound g hb hi
  have hc := g.posC
  have he : 0 ≤ 1-8*c^3-residue H b := by
    rw [residue_eq g hb]
    linarith only [mul_nonneg (pow_pos hc 3).le (sub_nonneg.mpr hi)]
  have he' : 0 ≤ H^4*(1-H^2) :=
    mul_nonneg (by positivity) (by linarith only [g.idC, hc])
  have hp := partialI_bound g.posH hc hb
  rw [zero_rateI g.pos]
  linarith only [hv, hp, he, he', show 1-8*c^3 = 1-(1-H^2)^3 by rw [g.idC]; ring]

theorem affine_rateI (A V H c b t : ℝ) :
    V*rateI A V H c b t =
      (V-t)*rateI A V H c b 0 + t*rateI A V H c b V := by
  unfold rateI
  ring

/-- The uniform upper bound for the divided inertia rate, including
the continuous extension at the vacuum surface. -/
theorem inertia_rate_bound (g : Geometry A V H c) (hb : 0 < b)
    (hi : 4 ≤ dipoleInertia A b H) (ht : 0 ≤ t) (htv : t ≤ V) :
    rateI A V H c b t ≤ 4*H^4*(3-2*H^2)/c^3 := by
  have hc := g.posC
  have he : 0 ≤ 1-8*c^3-residue H b := by
    rw [residue_eq g hb]
    linarith only [mul_nonneg (pow_pos hc 3).le (sub_nonneg.mpr hi)]
  have hv : c^3*rateI A V H c b V ≤ 4*H^4*(3-2*H^2) :=
    by linarith only [vacuum_bound g hb hi, he]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ g.pos
  linarith only [mul_le_mul_of_nonneg_left (zero_bound g hb hi) (sub_nonneg.mpr htv),
    mul_le_mul_of_nonneg_left hv ht, congrArg (fun z => z*c^3) (affine_rateI A V H c b t)]

/-- A complementary lower bound at i=4 for the singular central comparison. -/
theorem rate_at_four (g : Geometry A V H c) (hb : 0 < b)
    (hi : dipoleInertia A b H = 4) (ht : 0 ≤ t) (htv : t ≤ V) :
    0 < rateI A V H c b t := by
  have hh := g.posH
  have hc := g.posC
  have hv : 0 < rateI A V H c b V := by
    apply pos_of_mul_pos_right _ (pow_pos hc 3).le
    rw [vacuum_at_four g hb hi]
    have h : 0 < 3-2*H^2 := by linarith only [hc, g.idC]
    positivity
  have hz : 0 < rateI A V H c b 0 := by
    rw [zero_rateI g.pos]
    have hp := partialI_pos hh hc hb
    positivity
  apply pos_of_mul_pos_right _ g.pos.le
  rw [affine_rateI]
  rcases htv.eq_or_lt with he | hl
  · rw [he, sub_self, zero_mul, zero_add]
    exact mul_pos g.pos hv
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hl) hz) (mul_nonneg ht hv.le)

/-! ## Smallness of the contact level -/

theorem inertia_cap (g : Geometry A V H c) (ha : A ≤ 5/3) (hb : 0 < b) (hu : b < 2) :
    c^2*dipoleInertia A b H < 9/10 := by
  have h := (Inertia.scaled_cap g.posH g.ltH g.idA hb hu).1
  unfold Inertia.scaled at h
  rw [← g.idC] at h
  have hh := g.posH
  apply lt_of_lt_of_le h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr (g.outer ha).1) (show 0 ≤ 6*H+1 by positivity)]

theorem level_cap (g : Geometry A V H c) (ha : A ≤ 5/3)
    (hi : 0 < i) (hcap : c^2*i < 9/10) (hq : q ≤ 1/240) :
    q*i^2*V^5 < (2/9)*A := by
  have hc := g.posC
  have hv := g.pos
  have ha₀ := g.posA
  have h₁ : (c^2*i)^2 < (9/10)^2 := by nlinarith only [hcap, show 0 < c^2*i by positivity]
  have h₂ : (1/3)^4 ≤ H^4 :=
    pow_le_pow_left₀ (by norm_num) (g.outer ha).1 4
  have h₃ : (1/3)^4*(V^4*i^2) < (9/10)^2 := by
    rw [g.comp] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (show 0 ≤ V^4*i^2 by positivity)]
  have h₄ := mul_lt_mul_of_pos_right h₃ hv
  linarith only [h₄, (g.outer ha).2.2, ha₀,
    mul_le_mul_of_nonneg_right hq (show 0 ≤ i^2*V^5 by positivity)]

theorem tide_relation (k : Kernel A V U) (ha : 0 < A) (hv : 0 < V) (ht : 0 < T)
    (hl : L = tide A V U T) :
    (4*A-T/V^2)*(1+15*L*U) = 15*L*V^5 := by
  have hd := k.den ha hv ht
  unfold tide at hl
  linarith only [(eq_div_iff (mul_pos (by norm_num) hd).ne').mp hl]

/-- At or below the permitted level the normalized flux exceeds 2A.
The weak hypothesis on the level allows a neighborhood of a contact. -/
theorem flux_lower (k : Kernel A V U) (ha : 0 < A) (hv : 0 < V)
    (ht : 0 < T) (hl : L = tide A V U T) (hp : 0 ≤ L)
    (hcap : L*V^5 < (2/9)*A) : 2*A < T/V^2 := by
  have hd : 0 < 1+15*L*U := by have hu := k.pos ha hv; positivity
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [tide_relation k ha hv ht hl, hcap, mul_le_mul_of_nonneg_left k.lower hp]

/-- Sharp enough lower estimate for the divided electric rate. -/
theorem tide_rate_bound (ha : 1 < A) (hv : 0 < V) (hu : 0 < U)
    (hl : 0 ≤ L) (hy : 2*A < y) (ht : 0 < t) (htv : t ≤ V) :
    4*A^2/(15*V^6) ≤ rateL A V U L y t := by
  have ha₀ := zero_lt_one.trans ha
  have hx : 1 ≤ V^2/t^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have he : 4*A^2 ≤ y^2*(V^2/t^2+2)-4-2*A*y := by
    have hy' : 0 < 3*y+4*A := by linarith only [ha₀, hy]
    linarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx),
      mul_pos (sub_pos.mpr hy) hy', mul_pos (sub_pos.mpr ha)
        (show 0 < A+1 by positivity)]
  have hq : 1 ≤ (1+15*L*U)^2 := by nlinarith only [show 0 ≤ 15*L*U by positivity]
  have hc : 1/(15*V^7) ≤ (1+15*L*U)^2/(15*V^7) :=
    div_le_div_of_nonneg_right hq (by positivity)
  have hf := mul_le_mul (show V ≤ V+t by linarith only [ht]) hc
    (by positivity) (by positivity)
  unfold rateL
  apply le_trans _ (mul_le_mul hf he (by positivity) (by positivity))
  apply le_of_eq
  field_simp

/-- Numerical margin in the outer comparison, with the exact factor AH=1-c. -/
theorem rate_margin (g : Geometry A V H c) (ha : A ≤ 5/3)
    (hi : 0 < i) (hcap : c^2*i < 9/10) (hq : q ≤ 1/240) :
    2*q*i*(4*H^4*(3-2*H^2)/c^3) < 4*A^2/(15*V^6) := by
  have hc := g.posC
  have hh := g.posH
  have hv := g.pos
  have h₀ : 0 < 3-2*H^2 := by linarith only [hc, g.idC]
  have h₁ : 2*q*i ≤ 2*(1/240)*(1/c^2) := by
    have he : i ≤ 1/c^2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hcap])
    linarith only [he, mul_le_mul_of_nonneg_right hq hi.le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have h₂ : c*(3-2*H^2) < 8*(A*H)^2 := by
    rw [g.idAH]
    nlinarith only [(g.outer ha).2.1, mul_pos hc (pow_pos hh 2), sq_nonneg (c-4/9)]
  rw [g.comp] at h₂ ⊢
  field_simp
  apply lt_of_mul_lt_mul_left _ hh.le
  linarith only [h₂]

/-- Pointwise strict sign of the contact rate with no division by V-t. -/
theorem contact_strict (g : Geometry A V H c) (k : Kernel A V U)
    (ha : A ≤ 5/3) (hb : 0 < b) (hu : b < 2) (hi : 4 ≤ dipoleInertia A b H)
    (ht : 0 < t) (htv : t ≤ V) (hT : 0 < T)
    (hq : 0 ≤ q) (hq' : q ≤ 1/240) (hl : L = tide A V U T)
    (he : L = q*dipoleInertia A b H ^ 2) :
    2*q*dipoleInertia A b H*rateI A V H c b t < rateL A V U L (T/V^2) t := by
  have hip : 0 < dipoleInertia A b H := by linarith
  have hp : 0 ≤ L := by rw [he]; positivity
  have hcap := inertia_cap g ha hb hu
  have hs : L*V^5 < (2/9)*A := by rw [he]; exact level_cap g ha hip hcap hq'
  have hy := flux_lower k g.posA g.pos hT hl hp hs
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (inertia_rate_bound g hb hi ht.le htv)
      (by positivity)) ((rate_margin g ha hip hcap hq').trans_le
        (tide_rate_bound g.low g.pos (k.pos g.posA g.pos) hp hy ht htv))

end KerrGaps.Ratio
end
