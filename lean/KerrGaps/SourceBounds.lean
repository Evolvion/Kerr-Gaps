import KerrGaps.SourceAffine
import KerrGaps.Quadrupole
import KerrGaps.Region

/-!
# Unconditional signs on the quadrupole boxes

The following four bounds use the rate polynomials defined in SourceReal.
They take ranges for the state and the exterior functions, without taking
any polynomial sign or coefficient test as an input.
-/

noncomputable section
namespace KerrGaps.Source

open Poly
open Quadrupole (Endpoints)

def weighted (w β ρ θ p q : ℝ) : Quadrupole.Box :=
  ⟨w, p, q, θ, 2*β^2*ρ^2, (9-14*β^2)*(1+β)^2⟩

def bareBox (w β ρ X θ V H δ : ℝ) : Quadrupole.Box :=
  weighted w β ρ θ (P₀ .bare (compact β) ρ X (δ*V) (δ*H))
    (P₁ .bare (compact β) ρ X (δ*V) (δ*H))

def jointBox (w β ρ X θ V H : ℝ) : Quadrupole.Box :=
  weighted w β ρ θ (P₀ .joint (compact β) ρ X (9/2000*V) (9/2000*H))
    (P₁ .joint (compact β) ρ X (9/2000*V) (9/2000*H))

def highBox (w β ρ X θ V H : ℝ) : Quadrupole.Box :=
  weighted w β ρ θ (inner₀ β ρ X V H) (inner₁ β ρ X V H)

def energyBox (w β ρ X θ V H : ℝ) : Quadrupole.Box :=
  ⟨w, P₀ .bare (compact β) ρ X (1/20*V) (1/20*H),
    P₁ .bare (compact β) ρ X (1/20*V) (1/20*H), θ, 1, 15/2⟩

variable {β ρ X θ V H w δ : ℝ}

theorem weighted_endpoints (b : Region.Box β ρ X θ) (hw : 0 < w)
    {p q : ℝ} (l : 0 < endpoint .zero β ρ p q)
    (r : 0 < endpoint .weighted β ρ p q) : Endpoints (weighted w β ρ θ p q) := by
  have hb := b.beta_pos
  have hr := hb.trans_le b.input.1
  exact ⟨hw, by change 0 < 2*β^2*ρ^2; positivity, b.theta_pos.le, b.weighted.le, l, r⟩

theorem joint_chart (b : Region.Box β ρ X θ) : Chart joint β ρ X := by
  refine ⟨by norm_num [joint], by norm_num [joint], by norm_num [joint], b.beta_pos.le,
    ?_, b.input, b.slope_nonneg, ?_⟩ <;> norm_num [joint]
  · linarith only [b.beta_basic]
  · linarith only [b.slope_basic]

theorem outer_chart (b : Region.Box β ρ X θ) (hb : β ≤ 1/2) : Chart outer β ρ X := by
  refine ⟨by norm_num [outer], by norm_num [outer], by norm_num [outer], b.beta_pos.le,
    ?_, b.input, b.slope_nonneg, ?_⟩ <;> norm_num [outer]
  · linarith only [hb]
  · linarith only [b.slope_basic]

theorem energy_chart (b : Region.Box β ρ X θ) (hb : β < 463/1000) :
    Chart energy β ρ X := by
  refine ⟨by norm_num [energy], by norm_num [energy], by norm_num [energy], b.beta_pos.le,
    ?_, b.input, b.slope_nonneg, ?_⟩ <;> norm_num [energy]
  · linarith only [hb]
  · linarith only [b.slope_basic]

theorem low_chart (b : Region.Box β ρ X θ) (hb : β ≤ 17/25) : Chart low β ρ X := by
  refine ⟨by norm_num [low], by norm_num [low], by norm_num [low], b.beta_pos.le,
    ?_, b.input, b.slope_nonneg, ?_⟩ <;> norm_num [low]
  · linarith only [hb]
  · linarith only [b.slope_sharp]

theorem high_chart (b : Region.Box β ρ X θ) (hb : 17/25 ≤ β) (hr : ρ < 1) :
    High β ρ X :=
  ⟨hb, b.beta_sharp, ⟨b.input.1, hr⟩, (b.slope_high hb).le, b.slope_sharp⟩

/-- Sec. V C, including the additive tidal term. -/
theorem joint_endpoints (b : Region.Box β ρ X θ) (hw : 0 < w)
    (v : 0 ≤ V ∧ V ≤ 6) (h : 0 ≤ H ∧ H ≤ 15/4) :
    Endpoints (jointBox w β ρ X θ V H) := by
  have chart := joint_chart b
  have hp : 0 < (joint.maxL : ℝ) := by norm_num [joint]
  have hq : 0 < (joint.maxH : ℝ) := by norm_num [joint]
  have hv : 0 ≤ 9/2000*V ∧ 9/2000*V ≤ joint.maxL / (joint.denom : ℝ) := by
    norm_num [joint]; constructor <;> linarith only [v.1, v.2]
  have hh : 0 ≤ 9/2000*H ∧ 9/2000*H ≤ joint.maxH / (joint.denom : ℝ) := by
    norm_num [joint]; constructor <;> linarith only [h.1, h.2]
  exact weighted_endpoints b hw (chart.uniform joint_zero hp hq hv hh)
    (chart.uniform joint_weighted hp hq hv hh)

/-- Sec. V E, uniformly for the full interval of constant excesses. -/
theorem outer_endpoints (b : Region.Box β ρ X θ) (hb : β ≤ 1/2) (hw : 0 < w)
    (d : 0 ≤ δ ∧ δ ≤ 21243/1000000)
    (v : 0 ≤ V ∧ V ≤ 6) (h : 0 ≤ H ∧ H ≤ 15/4) :
    Endpoints (bareBox w β ρ X θ V H δ) := by
  have chart := outer_chart b hb
  have hp : 0 < (outer.maxL : ℝ) := by norm_num [outer]
  have hq : 0 < (outer.maxH : ℝ) := by norm_num [outer]
  have hv : 0 ≤ δ*V ∧ δ*V ≤ outer.maxL / (outer.denom : ℝ) := by
    refine ⟨mul_nonneg d.1 v.1, (mul_le_mul d.2 v.2 v.1 (by norm_num)).trans ?_⟩
    norm_num [outer]
  have hh : 0 ≤ δ*H ∧ δ*H ≤ outer.maxH / (outer.denom : ℝ) := by
    refine ⟨mul_nonneg d.1 h.1, (mul_le_mul d.2 h.2 h.1 (by norm_num)).trans ?_⟩
    norm_num [outer]
  exact weighted_endpoints b hw (chart.uniform outer_zero hp hq hv hh)
    (chart.uniform outer_weighted hp hq hv hh)

/-- Sec. V G, the pressure-restricted box. -/
theorem energy_endpoints (b : Region.Box β ρ X θ) (hb : β < 463/1000)
    (ht : θ ≤ 15/2) (hw : 0 < w)
    (v : 0 ≤ V ∧ V ≤ 86/25) (h : 0 ≤ H ∧ H ≤ 25/8) :
    Endpoints (energyBox w β ρ X θ V H) := by
  have chart := energy_chart b hb
  have hp : 0 < (energy.maxL : ℝ) := by norm_num [energy]
  have hq : 0 < (energy.maxH : ℝ) := by norm_num [energy]
  have hv : 0 ≤ 1/20*V ∧ 1/20*V ≤ energy.maxL / (energy.denom : ℝ) := by
    norm_num [energy]; constructor <;> linarith only [v.1, v.2]
  have hh : 0 ≤ 1/20*H ∧ 1/20*H ≤ energy.maxH / (energy.denom : ℝ) := by
    norm_num [energy]; constructor <;> linarith only [h.1, h.2]
  refine ⟨hw, one_pos, b.theta_pos.le, (one_mul θ).le.trans ht,
    chart.uniform energy_zero hp hq hv hh, ?_⟩
  simp only [energyBox, one_mul]
  exact chart.uniform energy_pressure hp hq hv hh

/-- Sec. V F below the cut. -/
theorem low_endpoints (b : Region.Box β ρ X θ) (hb : β ≤ 17/25) (hw : 0 < w)
    (v : 0 ≤ V ∧ V ≤ 229/40) (h : 0 ≤ H ∧ H ≤ 3723/1000) :
    Endpoints (bareBox w β ρ X θ V H (63/10000)) := by
  have chart := low_chart b hb
  have hp : 0 < (low.maxL : ℝ) := by norm_num [low]
  have hq : 0 < (low.maxH : ℝ) := by norm_num [low]
  have hv : 0 ≤ 63/10000*V ∧ 63/10000*V ≤ low.maxL / (low.denom : ℝ) := by
    norm_num [low]; constructor <;> linarith only [v.1, v.2]
  have hh : 0 ≤ 63/10000*H ∧ 63/10000*H ≤ low.maxH / (low.denom : ℝ) := by
    norm_num [low]; constructor <;> linarith only [h.1, h.2]
  exact weighted_endpoints b hw (chart.uniform low_zero hp hq hv hh)
    (chart.uniform low_weighted hp hq hv hh)

/-- Sec. V F on the high-β side, with the correction differentiated. -/
theorem high_endpoints (b : Region.Box β ρ X θ) (hb : 17/25 ≤ β) (hr : ρ < 1)
    (hw : 0 < w) (v : 0 ≤ V ∧ V ≤ 229/40) (h : 0 ≤ H ∧ H ≤ 3723/1000) :
    Endpoints (highBox w β ρ X θ V H) := by
  have g := high_chart b hb hr
  exact weighted_endpoints b hw
    (g.uniform high0_zero high1_zero high2_zero high3_zero v h)
    (g.uniform high0_weighted high1_weighted high2_weighted high3_weighted v h)

end KerrGaps.Source
end
