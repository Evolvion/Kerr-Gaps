import KerrGaps.InertiaKerr
import KerrGaps.RigidityBridgeInertia

/-!
# Construction of the spin-sequence estimates from projected data

The normalization crossing is at zero and the endpoint may be any
later vacuum point. The pointwise spin and inertia rate estimates are
conclusions. The final excess is assumed below the upper end of the
certified interval, as is automatic eventually for a minimizing
sequence when the limiting level is strictly below this endpoint.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

/-- K bounds both coefficients in the spin and inertia estimates. -/
def constant (m : ℝ) : ℝ := 288 + 1296000 / m

def segment (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Tail where
  stop := r
  q := matched p q
  i := inertia p
  V x := V (p.A x)
  t := p.t
  dq x := derivWithin (matched p q) (Ici x) x
  di x := (V (p.A x) - p.t x) / p.A x * iRate p x

/-- The extra pointwise assumptions on the tail are geometric bounds,
and an upper bound on the final spin. No estimates on intermediate spin levels
or on either derivative are supplied. -/
structure Data (c : Reference) (p : Region.Path) (q : ℝ → ℝ) (r : ℝ) : Prop where
  past : History c p q
  time : 0 ≤ r
  flow : Region.Flow p r
  cont : ContinuousOn q (Iic r)
  projected : Projected p q r
  low : ∀ x ∈ Icc 0 r, p.A x ≤ 5/3
  cap : ∀ x ∈ Icc 0 r, p.t x ≤ V (p.A x)
  observed : matched p q r ≤ 21243/1000000

variable {c : Reference} {p : Region.Path} {q : ℝ → ℝ} {x r m : ℝ}

namespace Data

variable (f : Data c p q r)
include f

theorem point (hx : x ∈ Icc 0 r) : PointData p x :=
  ⟨restrict f.flow hx.2,f.cap _ hx,f.low _ hx⟩

theorem small (x : ℝ) (hx : x ∈ Icc 0 r) : V (p.A x) ≤ 4/3 := by
  have ha := f.flow.low x hx.2
  nlinarith only [V_square ha, ha, f.low x hx]

theorem kerr (x : ℝ) (hx : x ∈ Icc 0 r) : 4 ≤ inertia p x := by
  apply (f.point hx).kerr
  intro z hz
  rcases le_total z 0 with h|h
  · exact f.past.vacuum z h
  · exact f.cap z ⟨h,hz.trans hx.2⟩

theorem continuous_gap (δ : ℝ) : ContinuousOn (outerGap p q vA hA δ) (Icc 0 r) :=
  (outer_cont f.flow f.cont (Legendre.vA_continuous.mono Ioc_subset_Ioi_self)
    (Legendre.hA_continuous.mono Ioc_subset_Ioi_self) δ).mono
    (fun z hz => ⟨hz.2,f.low z hz⟩)

theorem continuous_level : ContinuousOn (matched p q) (Icc 0 r) := by
  have hs : ContinuousOn (sensitivity p) (Icc 0 r) := by
    rw [sensitivity_eq p q]
    exact (f.continuous_gap 0).sub (f.continuous_gap 1)
  exact (f.continuous_gap 0).div hs (fun _ hx => (f.point hx).coefficient.1.ne')

theorem base : level c < matched p q 0 := by
  have hz := left_mem_Icc.mpr f.time
  have hs := (f.point hz).coefficient.1
  have hh := f.past.positive (x := 0) le_rfl
  rw [raw_left (f.low _ hz),left,gap_matched hs] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh hs.le)

/-- A strict excess above a fixed comparison level persists, including
through a vacuum continuation. -/
theorem propagate {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r)
    (hδ : 0 ≤ δ ∧ δ ≤ 21243/1000000) (hstart : δ < matched p q a) :
    δ < matched p q b := by
  have hsub : Icc a b ⊆ Icc 0 r := Icc_subset_Icc ha hb
  have hs := (f.point (x := a) ⟨ha,hab.trans hb⟩).coefficient.1
  have hg : 0 < outerGap p q vA hA δ a := by
    rw [gap_matched hs]
    exact mul_pos hs (sub_pos.mpr hstart)
  have he : 0 < outerGap p q vA hA δ b := by
    refine Comparison.positive (r := fixedSource .bare p vA hA δ)
      ((f.continuous_gap δ).mono hsub)
      ((cont_damping f.flow).mono (hsub.trans Icc_subset_Iic_self)) ?_ ?_ hg
      (right_mem_Icc.mpr hab)
    · intro z hz
      have hz' := hsub (Ico_subset_Icc_self hz)
      exact bare_derivative f.flow f.projected (hz.2.trans_le hb) (f.cap z hz')
        (Legendre.laws (f.flow.low z hz'.2)) δ
    · intro z hz
      have hz' := hsub (Ico_subset_Icc_self hz)
      obtain ⟨v,hv,hc⟩ := margin
      have hl := outer_margin hv hc f.flow (hz.2.trans_le hb) (f.low _ hz') (f.cap _ hz') hδ
      exact (mul_nonneg (by positivity) (sub_nonneg.mpr (f.cap _ hz'))).trans hl
  have hp := (f.point (x := b) ⟨ha.trans hab,hb⟩).coefficient.1
  rw [gap_matched hp] at he
  exact sub_pos.mp (pos_of_mul_pos_right he hp.le)

theorem sandwich (hx : x ∈ Icc 0 r) :
    level c < matched p q x ∧ matched p q x ≤ matched p q r := by
  have hlo := f.propagate le_rfl hx.1 hx.2 f.past.range f.base
  refine ⟨hlo,?_⟩
  have hp := f.propagate le_rfl f.time le_rfl f.past.range f.base
  by_contra! h
  exact (lt_irrefl _) (f.propagate hx.1 hx.2 le_rfl
    ⟨f.past.range.1.trans hp.le,f.observed⟩ h)

theorem derivative (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    (hx : x ∈ Ico 0 r) :
    HasDerivWithinAt (matched p q) ((segment p q r).dq x) (Ici x) x ∧
      V (p.A x) - p.t x ≤ constant m * inertia p x ^ 2 * V (p.A x)^6 *
        (segment p q r).dq x := by
  have hx' := Ico_subset_Icc_self hx
  obtain ⟨hl,hu⟩ := f.sandwich hx'
  obtain ⟨d,hd,h₀,h₁⟩ := spin_rate hm hc f.flow f.projected hx.2 (f.low _ hx') (f.cap _ hx')
    ⟨f.past.range.1.trans hl.le,hu.trans f.observed⟩
  have he : (segment p q r).dq x = d := hd.derivWithin (uniqueDiffWithinAt_Ici _)
  rw [he]
  refine ⟨hd,h₁.trans ?_⟩
  have h₂ : 0 ≤ 288 * inertia p x ^ 2 * V (p.A x)^6 * d := by positivity
  unfold constant
  linarith only [h₂]

/-- Every part of the two tail rate estimates follows from Data. -/
theorem estimates (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z) :
    (segment p q r).Estimates (constant m) (level c) where
  time := f.time
  pos := by unfold constant; positivity
  base := f.base.le
  cq := f.continuous_level
  ci := (inertia_cont f.flow).mono Icc_subset_Iic_self
  ip _ hx := (f.point hx).dipole.1
  geometry x hx := by
    have hu := Ico_subset_Icc_self hx
    exact ⟨V_pos (f.flow.low x hu.2),f.small x hu,(f.flow.post x hu.2).le,f.cap x hu⟩
  derivQ _ hx := (f.derivative hm hc hx).1
  derivI _ hx := inertia_derivative f.flow hx.2
  spin _ hx := (f.derivative hm hc hx).2
  inertia x hx := by
    have hu := Ico_subset_Icc_self hx
    have hl := (f.point hu).inertia_rate (f.small x hu)
    exact hl.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1296000/m))
      (sub_nonneg.mpr (f.cap x hu)))

/-- At the matching point the two local readouts are the physical
spin coefficient and inertia, with the normalization of Matching. -/
theorem surface {u : Matching.Surface} (tr : Trace p q vA hA r u) :
    1 + matched p q r = u.Qbar ∧ inertia p r = u.Ibar := by
  have hs := (f.point (right_mem_Icc.mpr f.time)).coefficient.1
  constructor
  · have hh := tr.gap (u.Qbar - 1)
    rw [gap_matched hs,Matching.match_bare tr.adm,sub_self,mul_zero] at hh
    linarith only [(mul_eq_zero.mp hh).resolve_left hs.ne']
  · have he : H (p.A r) = u.h := by
      rw [tr.A,H,surface_V tr.adm tr.hc]
      unfold Matching.Surface.A
      ring
    unfold inertia
    rw [he,tr.A]
    exact (Matching.inertia_slope tr.adm tr.hc (B := b p r) (by
      unfold b
      rw [tr.A,tr.W,sub_add_cancel])).symm

/-- The only extra radius inputs are the normalized radial equation
and its Schwarzschild value at the end of the segment. -/
theorem geometry {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 r))
    (hpos : ∀ z ∈ Icc 0 r, 0 < y z)
    (dy : ∀ z ∈ Ico 0 r,
      HasDerivWithinAt y (y z * (p.A z - p.t z) / p.A z) (Ici z) z)
    (hv : y r * C (p.A r) = 1) :
    Geometry r y (fun z => V (p.A z)) p.A p.t where
  time := f.time
  cy := hy
  cv := (cont_V f.flow).mono Icc_subset_Iic_self
  ca := f.flow.ca.mono Icc_subset_Iic_self
  positive z hz := by
    have g := (f.point hz).geom
    exact ⟨hpos z hz,g.pos,sub_pos.mp g.posH⟩
  matter z hz := ⟨(f.flow.post z hz.2.le).le,f.cap _ (Ico_subset_Icc_self hz)⟩
  dy := dy
  dv z hz := by
    have g := (f.point (Ico_subset_Icc_self hz)).geom
    apply ((V_deriv g.low).comp_hasDerivWithinAt z (f.flow.da z hz.2)).congr_deriv
    have ha := g.posA
    rw [g.vac]
    unfold Region.rateA
    field_simp
  da z hz := by
    rw [V_square (f.flow.low z hz.2.le)]
    exact f.flow.da z hz.2
  vacuum := by
    unfold C H at hv
    rw [mul_comm (V (p.A r))]
    exact hv

end Data

/-- From projected equations to both the inward and outward inputs for
rigidity. One margin is chosen for every member of the sequence, including
arbitrarily long tails. The only assumed convergence is that of spin. -/
theorem sequence (hm : 0 < m) (hc : ∀ z ∈ domain, m ≤ pair z)
    {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hspin : Tendsto (fun n => 1 + matched (p n) (q n) (r n)) atTop (𝓝 (1 + level c)))
    {R : ℝ → ℝ} (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (hr : ContinuousOn R (Iic 0)) (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (hdr : ∀ z < 0, HasDerivWithinAt R (drift (R z)) (Ici z) z) :
    SpinSequence (fun n => segment (p n) (q n) (r n))
      (fun n => error m c (p n) (q n)) (constant m) (level c) ∧
    ∀ᶠ n in atTop,
      Passage (p n).A (p n).t (error m c (p n) (q n)) (fun z => (p n).A z - (p n).t z)
        R 16 := by
  refine ⟨⟨?_,hspin,?_,?_⟩,?_⟩
  · exact f.mono (fun _ hn => hn.estimates hm hc)
  · filter_upwards [f] with n hn
    exact fun _ hx => (hn.point (Ico_subset_Icc_self hx)).ceiling
  · refine ⟨factor m * 400,(mul_pos (factor_pos hm) (by norm_num)).le,?_⟩
    filter_upwards [f] with n hn
    exact hn.past.crossing_coefficient (hn.low 0 (left_mem_Icc.mpr hn.time)) hm
  · filter_upwards [f,hcross] with n hn he
    exact hn.past.passage hm hc he hr hrange hdr

end KerrGaps.Rigidity.Bridge
