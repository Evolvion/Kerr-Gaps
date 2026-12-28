import KerrGaps.RigidityRadius
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The mass law of the incoming uniform reference

At the join A=5/3, y=9/4. The interior mass law follows from the
reference differential equations. The incoming arc visits every
radius between zero and the join. We never assume that the stellar
surfaces converge to that radius.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

theorem control_core {a : ℝ} (ha : 5/3 ≤ a) : control a = (a+1)/2 := by
  unfold control
  rw [min_eq_right]
  apply (Real.le_sqrt (by linarith) (by nlinarith)).mpr
  nlinarith

theorem metric_core {a : ℝ} (ha : 5/3 ≤ a) : metric a = (a-1)/2 := by
  unfold metric
  rw [control_core ha]
  ring

/-- Incoming uniform-sphere reference with the data at the vacuum join. -/
structure SphereArc (R Y : ℝ → ℝ) (u : ℝ) : Prop where
  past : u ≤ 0
  joinA : R u = 5/3
  joinY : Y u = 9/4
  before : ∀ x ≤ u, 5/3 ≤ R x
  radius : Radius R (fun x => metric (R x)) Y

namespace SphereArc

variable {R Y : ℝ → ℝ} {u : ℝ}

/-- The quantity proportional to mean density is constant on the arc. -/
def density (R Y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - ((R x - 1)/2)^2) * (Y x ^ 2)⁻¹

theorem density_rate (p : SphereArc R Y u) {x : ℝ} (hx : x < u)
    (hr : HasDerivWithinAt R (drift (R x)) (Ici x) x) :
    HasDerivWithinAt (density R Y) 0 (Ici x) x := by
  have hh := p.before x hx.le
  have hy := p.radius.pos x (hx.le.trans p.past)
  have ha : 0 < R x := by linarith
  have h₁ := (((hr.sub_const 1).div_const 2).fun_pow 2).const_sub 1
  have h₂ := ((p.radius.deriv x (hx.trans_le p.past)).fun_pow 2).inv
    (pow_ne_zero _ hy.ne')
  unfold density
  convert h₁.fun_mul h₂ using 1
  norm_num [drift,control_core hh,metric_core hh]
  field_simp
  ring

theorem density_law (p : SphereArc R Y u)
    (cr : ContinuousOn R (Iic 0))
    (hr : ∀ x < 0, HasDerivWithinAt R (drift (R x)) (Ici x) x)
    {x : ℝ} (hx : x ≤ u) :
    1 - metric (R x)^2 = 2 * (4/9 : ℝ)^3 * Y x ^ 2 := by
  have hu : Icc x u ⊆ Iic 0 := fun _ hz => hz.2.trans p.past
  have hc : ContinuousOn (density R Y) (Icc x u) := by
    refine (continuousOn_const.sub ((((cr.mono hu).sub continuousOn_const).div_const 2).pow
      2)).mul (((p.radius.cont.mono hu).pow 2).inv₀ ?_)
    exact fun z hz => pow_ne_zero _ (p.radius.pos z (hu hz)).ne'
  have he := abs_increment_le (g := fun _ => 0) hx hc continuousOn_const (by
    intro z hz
    exact ⟨0,0,p.density_rate hz.2 (hr z (hz.2.trans_le p.past)),
      hasDerivWithinAt_const _ _ _,by norm_num⟩)
  have hd : density R Y u = density R Y x :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_zero] using he))
  have hs : density R Y u = 2 * (4/9 : ℝ)^3 := by norm_num [density,p.joinA,p.joinY]
  rw [metric_core (p.before _ hx),← hs,hd]
  unfold density
  have hy := p.radius.pos x (hx.trans p.past)
  field_simp

/-- A positive radius cannot persist for the entire past. If Y were
always greater than r then Y' ≥ r/5 on an arbitrarily long interval. -/
theorem reaches (p : SphereArc R Y u) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (9/4)) :
    ∃ x ≤ u, Y x = r := by
  have hrs := hr.1
  obtain ⟨a,ha,ha'⟩ : ∃ a ≤ u, Y a ≤ r := by
    by_contra! h
    let a := u - 5 * Y u / r
    have hu := p.radius.pos u p.past
    have ha : a ≤ u := sub_le_self _ (by positivity)
    have hc : ContinuousOn Y (Icc a u) := p.radius.cont.mono
      (fun _ hz => hz.2.trans p.past)
    have hi := increment_le (f := fun z => r/5*z) ha
      (continuousOn_const.mul continuousOn_id) hc (by
        intro z hz
        have hb := p.before z hz.2.le
        have hp : 0 < R z := by linarith
        have hm : r/5 ≤ Y z * metric (R z) / R z := by
          apply (le_div_iff₀ hp).mpr
          rw [metric_core hb]
          linarith only [mul_nonneg (sub_nonneg.mpr (h z hz.2.le).le)
            (show 0 ≤ R z - 1 by linarith),
            mul_nonneg hrs.le (show 0 ≤ R z - 5/3 by linarith)]
        refine ⟨_,_,((hasDerivAt_id' z).const_mul (r/5)).hasDerivWithinAt,
          p.radius.deriv z (hz.2.trans_le p.past),?_⟩
        simpa using hm)
    have heq : r/5*u - r/5*a = Y u := by unfold a; field_simp; ring
    linarith only [hi,heq,p.radius.pos a (ha.trans p.past)]
  have hc : ContinuousOn Y (Icc a u) := p.radius.cont.mono (fun _ hz => hz.2.trans p.past)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ha hc
    (show r ∈ Icc (Y a) (Y u) from ⟨ha',hr.2.le.trans_eq p.joinY.symm⟩)
  exact ⟨x,hx.2,he⟩

/-- The uniform profile follows from the normalized gap and radius
estimate at the crossing. The sample times are supplied by the arc. -/
theorem profile (ref : SphereArc R Y u)
    {A t e h y m : ℕ → ℝ → ℝ} {K : ℝ}
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, Radius (A n) (h n) (y n))
    (hzero : Tendsto (fun n => y n 0) atTop (𝓝 (Y 0)))
    (hmono : ∀ᶠ n in atTop, Monotone (m n))
    (hbound : ∀ᶠ n in atTop, ∀ r, m n r ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ≤ 0, ∀ᶠ n in atTop, m n (y n x) = fraction (y n x) (h n x)) :
    TendstoUniformly m sphere atTop := by
  have hs (r : Ioo (0 : ℝ) (9/4)) := ref.reaches r.property
  let X := fun r => (hs r).choose
  have past (r) : X r ≤ 0 := (hs r).choose_spec.1.trans ref.past
  have at_radius (r) : Y (X r) = r.val := (hs r).choose_spec.2
  obtain ⟨j,hj⟩ := p.exists
  refine uniform_sphere_profile
    (H := fun r => metric (R (X r))) (h := fun n r => h n (X r))
    (y := fun n r => y n (X r)) hmono hbound ?_ ?_ ?_ ?_
  · intro r
    have hh := ref.density_law hj.cr hj.dr (x := X r) (hs r).choose_spec.1
    rw [at_radius] at hh
    exact hh
  · intro r
    have hh := Radius.tendsto p he hy ref.radius hzero (past r)
    rw [at_radius] at hh
    exact hh
  · exact fun r => Passage.tendsto_metric p he (past r)
  · exact fun r => hm (X r) (past r)

end SphereArc
end KerrGaps.Rigidity
