import KerrGaps.RigidityElectricFlow
import KerrGaps.RigidityBridgeEndpoint

/-!
# A uniform electric estimate on the tail

The projected bound T/t² < 10 controls the apparently singular factor
in the divided electric rate, since T/V² ≤ T/t². In particular there
is no need to assume t ≥ V/2 or positivity of the local readout. The
constant is uniform over all cuts and all stars with the same target
and neighborhood.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior

/-- A common coefficient for the entire neighborhood of a target l. -/
def electricConstant (l a : ℝ) : ℝ := 40 * (1+15*(|l|+|a|))^2

theorem electricConstant_pos (l a : ℝ) : 0 < electricConstant l a := by
  unfold electricConstant
  positivity

private theorem bracket {A v t T : ℝ} (ha : 1 < A) (hu : A ≤ 5/3)
    (ht : 0 < t) (hcap : t ≤ v) (hT : 0 < T) (hY : T/t^2 < 10) :
    |(T/v^2)^2*(v^2/t^2+2)-4-2*A*(T/v^2)| ≤ 300 := by
  have hv := ht.trans_le hcap
  have hy : 0 < T/v^2 := by positivity
  have h₁ : T/v^2 ≤ T/t^2 := div_le_div_of_nonneg_left hT.le (by positivity)
    (pow_le_pow_left₀ ht.le hcap 2)
  have he : (T/v^2)^2*(v^2/t^2+2) = T/v^2*(T/t^2+2*(T/v^2)) := by
    field_simp
  have h₂ : T/v^2*(T/t^2+2*(T/v^2)) ≤ 10*30 :=
    mul_le_mul (h₁.trans hY.le) (by linarith only [hY,h₁]) (by positivity) (by norm_num)
  have hp := zero_lt_one.trans ha
  have h₃ := mul_le_mul hu (h₁.trans hY.le) hy.le (by norm_num)
  rw [he,abs_le]
  constructor
  · linarith only [h₃,show 0 ≤ T/v^2*(T/t^2+2*(T/v^2)) by positivity]
  · linarith only [h₂,mul_pos hp hy]

private theorem factor_bound {A v H c L l a : ℝ} (g : Ratio.Geometry A v H c) (hs : v ≤ 4/3)
    (hL : |L-l| < a) :
    (1+15*L*Ratio.primitive v)^2 ≤ (1+15*(|l|+|a|))^2 := by
  have hv := g.pos
  have hu := g.kernel.pos g.posA hv
  have hu' : Ratio.primitive v ≤ 1 := by
    rcases le_total v 1 with h|h
    · have hv' : v^5 ≤ 1 := pow_le_one₀ hv.le h
      linarith only [hv',g.kernel.upper,hu,mul_lt_mul_of_pos_right g.low hu]
    · have hh : 4/3 ≤ A := by nlinarith only [h,g.vac,g.low]
      linarith only [pow_le_pow_left₀ hv.le hs 5,g.kernel.upper,mul_le_mul_of_nonneg_right hh hu.le]
  have hl : |L| ≤ |l|+|a| := by
    linarith only [hL,abs_sub_abs_le_abs_sub L l,le_abs_self a]
  apply sq_le_sq.mpr
  rw [abs_of_pos (show 0 < 1+15*(|l|+|a|) by positivity)]
  apply le_trans (abs_add_le ..)
  rw [abs_one,abs_mul,abs_mul,abs_of_pos hu,abs_of_pos (by norm_num : (0:ℝ) < 15)]
  linarith only [mul_le_mul hl hu' hu.le (by positivity)]

private theorem rate_bound {A v H c t T L l a : ℝ} (g : Ratio.Geometry A v H c)
    (hu : A ≤ 5/3) (hs : v ≤ 4/3) (ht : 0 < t) (hcap : t ≤ v) (hT : 0 < T)
    (hY : T/t^2 < 10) (hL : |L-l| < a) :
    |Ratio.rateL A v (Ratio.primitive v) L (T/v^2) t| * v^6 ≤ electricConstant l a := by
  have hv := g.pos
  have h₀ : v+t ≤ 2*v := by linarith only [hcap]
  have h₁ := div_le_div_of_nonneg_right (factor_bound g hs hL)
    (show 0 ≤ 15*v^7 by positivity)
  have h₂ := mul_le_mul h₀ h₁ (by positivity) (by positivity)
  have h₃ := mul_le_mul h₂ (bracket g.low hu ht hcap hT hY) (abs_nonneg _) (by positivity)
  unfold Ratio.rateL
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (v+t)*((1+15*L*Ratio.primitive v)^2/(15*v^7))
    by positivity)]
  apply (mul_le_mul_of_nonneg_right h₃ (pow_pos hv 6).le).trans
  unfold electricConstant
  apply le_of_eq
  field_simp
  ring

variable {p : Region.Path} {x r : ℝ}

/-- This absolute-value estimate is valid even for t < V/2. -/
theorem PointData.electric_rate (f : PointData p x) (hs : V (p.A x) ≤ 4/3) {l a : ℝ}
    (hL : |electric p x-l| < a) :
    |(V (p.A x)-p.t x)/p.A x*electricRate p x| * V (p.A x)^6 ≤
      electricConstant l a * (V (p.A x)-p.t x) := by
  have g := f.geom
  have hl := sub_nonneg.mpr f.cap
  have hp := div_nonneg hl g.posA.le
  have h : |electricRate p x| * V (p.A x)^6 ≤ electricConstant l a :=
    rate_bound g f.low hs (f.flow.post x le_rfl) f.cap (f.flow.T_pos x le_rfl)
      f.flow.Y_bound.2 hL
  rw [abs_mul,abs_of_nonneg hp,mul_assoc,mul_comm (electricConstant l a)]
  exact mul_le_mul (div_le_self hl g.low.le) h (by positivity) hl

variable {c : Reference} {q : ℝ → ℝ}

/-- Use a common coefficient D for all the tidal modes. -/
theorem Data.electric_bound (f : Data c p q r) {l a D : ℝ} (h : electricConstant l a ≤ D) :
    (segment p q r).LocalRate (electric p) l a D 6 where
  cont := (electric_cont f.flow).mono Icc_subset_Iic_self
  rate x hx hL := by
    have hz : x ∈ Icc 0 r := Ico_subset_Icc_self hx
    have g := f.point hz
    exact ⟨_, electric_derivative f.flow hx.2, (g.electric_rate (f.small x hz) hL).trans
      (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr g.cap))⟩

theorem Data.electric_local (f : Data c p q r) (l a : ℝ) :
    (segment p q r).LocalRate (electric p) l a (electricConstant l a) 6 :=
  f.electric_bound le_rfl

section Sequence

variable {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
  {R B : ℝ → ℝ} {v h c₀ l β a D : ℝ}

/-- The electric component of Readouts requires just the reference
flux law and its positive lower bound. On the sequence side the actual
flux and the readout identity follow from the projected data. -/
theorem electric_crossing (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (g : Ratio.Geometry (R 0) v h c₀)
    (href : Law.electric.Solution R (fun z => control (R z)) B 36)
    (hβ : 0 < β) (hb : ∀ z ≤ 0, β ≤ B z)
    (hvalue : Ratio.tide (R 0) v (Ratio.primitive v) (B 0) = l) :
    Crossing Law.electric (fun n => (p n).A) (fun n => (segment (p n) (q n) (r n)).t)
      R (fun n => electric (p n)) l (Ratio.tide (R 0) v (Ratio.primitive v)) := by
  refine ⟨36,β,(fun n => (p n).T),B,hβ,?_,href,hb,?_,hvalue⟩
  · exact f.mono (fun _ hn => hn.past.electric)
  · have hv : V (R 0) = v := by
      unfold V
      rw [← g.vac,Real.sqrt_sq g.pos.le]
    filter_upwards [hcross] with n hn
    unfold electric
    rw [hn,hv]

/-- Sequence form of the electric hypothesis of Bridge.responses. -/
theorem electric_local (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hD : electricConstant l a ≤ D) :
    ∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate (electric (p n)) l a D 6 :=
  f.mono (fun _ hn => hn.electric_bound hD)

end Sequence

end KerrGaps.Rigidity.Bridge
