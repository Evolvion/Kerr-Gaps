import KerrGaps.SharpDerivative
import KerrGaps.Quadrupole

/-!
# Sharp quadrupole comparison with a moving transition

The interior sign uses the Bernstein controls at the reference values.
The outer rate is a separate input. No assumption on the number, order
or transversality of the transitions is required.
-/

noncomputable section
namespace KerrGaps.Sharp

open Set Filter Matching
open scoped Topology

/-- The non-strict outer rate needed after an initial positive seed. -/
def OuterRate (p : Region.Path) (q Ve He : ℝ → ℝ) (δ R : ℝ) : Prop :=
  ∀ y < R, p.A y ≤ 5/3 →
    ∃ d ≥ damping p y * outerGap p q Ve He δ y,
      HasDerivWithinAt (outerGap p q Ve He δ) d (Ici y ∩ p.A ⁻¹' Iic (5/3)) y

theorem V_square {A : ℝ} (ha : 1 < A) : (V A)^2 = A^2-1 :=
  Real.sq_sqrt (by nlinarith only [ha])

theorem V_pos {A : ℝ} (ha : 1 < A) : 0 < V A :=
  Real.sqrt_pos.mpr (by nlinarith only [ha])

theorem H_pos {A : ℝ} (ha : 1 < A) : 0 < H A := by
  unfold H
  nlinarith only [V_square ha, ha, V_pos ha]

variable {p : Region.Path} {q Ve He : ℝ → ℝ} {R δ : ℝ} {x : Surface}
  (f : Region.Flow p R) (c : Reference)

include f

theorem outer_cont (hq : ContinuousOn q (Iic R))
    (hv : ContinuousOn Ve (Ioc 1 (5/3))) (hh : ContinuousOn He (Ioc 1 (5/3)))
    (δ : ℝ) :
    ContinuousOn (outerGap p q Ve He δ) (Iic R ∩ p.A ⁻¹' Iic (5/3)) := by
  let S := Iic R ∩ p.A ⁻¹' Iic (5/3)
  have sub : S ⊆ Iic R := inter_subset_left
  have ha := f.ca.mono sub
  have ht := f.cT.mono sub
  have hw := f.cw.mono sub
  have hmap : MapsTo p.A S (Ioc 1 (5/3)) := fun y hy => ⟨f.low y hy.1, hy.2⟩
  have cv := hv.comp ha hmap
  have ch := hh.comp ha hmap
  have hV : ContinuousOn (fun y => V (p.A y)) S :=
    ((ha.pow 2).sub continuousOn_const).sqrt
  have hH := ha.sub hV
  have pv (y : ℝ) (hy : y ∈ S) : 0 < V (p.A y) := V_pos (f.low y hy.1)
  have ph (y : ℝ) (hy : y ∈ S) : 0 < H (p.A y) := H_pos (f.low y hy.1)
  have hF : ContinuousOn (fun y => Projection.F (p.A y) (V (p.A y)) (p.T y)) S :=
    ((((ha.const_mul 2).add ht).mul hH).div_const 3).add
      (ht.div (hV.const_mul 6) (fun y hy => (mul_pos (by norm_num) (pv y hy)).ne'))
  have hy : ContinuousOn (fun y => p.T y/(2*H (p.A y)*(V (p.A y))^2)) S :=
    ht.div ((hH.const_mul 2).mul (hV.pow 2)) (fun y h =>
      (mul_pos (mul_pos (by norm_num) (ph y h)) (pow_pos (pv y h) 2)).ne')
  have hm := (cv.add (hy.mul ch)).div (hH.pow 2) (fun y h => (pow_pos (ph y h) 2).ne')
  exact (hq.mono sub).sub (hF.add ((((hw.sub (hH.const_mul 4)).pow 2).div_const 36).mul
    (((hy.mul (continuousOn_const.add (hH.mul hV))).sub continuousOn_const).add
      ((hm.const_mul (5*δ)).div_const 8))))

/-- The non-strict version starts at a finite sphere with positive gap. -/
theorem uniform_seed (cap : ∀ y ≤ R, p.t y ≤ s p y/2)
    (hq : ContinuousOn q (Iic R)) (dq : Projected p q R)
    (hv : ContinuousOn Ve (Ioc 1 (5/3))) (hh : ContinuousOn He (Ioc 1 (5/3)))
    (v₀ : 0 < Ve (5/3)) (h₀ : 0 < He (5/3)) (tr : Trace p q Ve He R x)
    (checks : Checks c (joinData c Ve He (delta c Ve He)))
    (outer : OuterRate p q Ve He (delta c Ve He) R)
    (seed : ∃ a ≤ R, p.A a ≤ 5/3 ∧ 0 < outerGap p q Ve He (delta c Ve He) a) :
    (referenceSurface c Ve He).Qbar < x.Qbar := by
  obtain ⟨a, ha, low, pos⟩ := seed
  let δ := delta c Ve He
  let j := joinData c Ve He δ
  have hδ : (referenceSurface c Ve He).Qbar = 1+δ := by unfold δ delta; ring
  have sub : Icc a R ⊆ Iic R := Icc_subset_Iic_self
  rw [hδ]
  refine Quadrupole.uniform tr.adm ha (f.ca.mono sub) ((cont_damping f).mono sub)
    ((outer_cont f hq hv hh δ).mono (inter_subset_inter sub (Subset.refl _)))
    ((inner_cont f c j hq).mono (inter_subset_inter sub (Subset.refl _)))
    ?_ (fun y hy => outer y hy.2) ?_ low pos (f.low R le_rfl) (f.post R le_rfl).le
    (cap R le_rfl) tr.vacuum (tr.gap δ)
  · exact fun _ _ he => join_gap (reference_matches c v₀ h₀) q he
  · intro y hy hi
    obtain ⟨d,hd,hder⟩ := inner_rate f c j dq cap checks y hy.2 hi
    exact ⟨d,hd.le,hder⟩

/-- A nonnegative source which is strictly positive in matter.
At a transition this version assumes the derivative of the extended
outer expression on the full forward ray. -/
def OuterSource (p : Region.Path) (q Ve He : ℝ → ℝ) (δ R : ℝ) : Prop :=
  ∀ y < R, p.A y ≤ 5/3 → ∃ r : ℝ, 0 ≤ r ∧ (p.t y < V (p.A y) → 0 < r) ∧
    HasDerivWithinAt (outerGap p q Ve He δ)
      (damping p y * outerGap p q Ve He δ y + r) (Ici y) y

omit f in
theorem OuterSource.rate (h : OuterSource p q Ve He δ R) : OuterRate p q Ve He δ R := by
  intro y hy ha
  obtain ⟨r, hr, _, hder⟩ := h y hy ha
  exact ⟨_, le_add_of_nonneg_right hr, hder.mono inter_subset_left⟩

theorem outer_seed (hc : ContinuousOn (outerGap p q Ve He δ) (Iic R ∩ p.A ⁻¹' Iic (5/3)))
    (hz : Tendsto (outerGap p q Ve He δ) atBot (𝓝 0))
    (hm : ∀ᶠ y in atBot, p.t y < V (p.A y))
    (outer : OuterSource p q Ve He δ R) :
    ∃ a ≤ R, p.A a ≤ 5/3 ∧ 0 < outerGap p q Ve He δ a := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((eventually_le_atBot R).and
    (f.centerA.eventually_lt_const (show (1 : ℝ) < 5/3 by norm_num)))
  have haR := (ha a le_rfl).1
  let e := outerGap p q Ve He δ
  have src (y : ℝ) : ∃ r, y < a → 0 ≤ r ∧ (p.t y < V (p.A y) → 0 < r) ∧
      HasDerivWithinAt e (damping p y * e y + r) (Ici y) y := by
    by_cases h : y < a
    · obtain ⟨r, hr⟩ := outer y (h.trans_le haR) (ha y h.le).2.le
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hy => (h hy).elim⟩
  let r (y : ℝ) := (src y).choose
  have hs (y : ℝ) := (src y).choose_spec
  refine ⟨a, haR, (ha a le_rfl).2.le, Comparison.from_center (r := r)
    (hc.mono (fun y hy => ⟨(ha y hy).1, (ha y hy).2.le⟩))
    (cont_damping (restrict f haR)) (fun y hy => (hs y hy).2.2) hz ?_
    (fun y hy => (hs y hy).1)⟩
  filter_upwards [eventually_lt_atBot a, hm] with y hy hty
  have hf := restrict f (ha y hy.le).1
  refine ⟨?_, (hs y hy).2.1 hty⟩
  exact div_nonpos_of_nonpos_of_nonneg (hf.damping_neg.1.trans hf.damping_neg.2.le)
    (hf.posA y le_rfl).le

/-- Spin quadrupole inequality with the actual uniform surface readout.
The regular-center limit and the pressure sign near the center now
supply the finite starting sphere. -/
theorem uniform (cap : ∀ y ≤ R, p.t y ≤ s p y/2)
    (hq : ContinuousOn q (Iic R)) (dq : Projected p q R)
    (hv : ContinuousOn Ve (Ioc 1 (5/3))) (hh : ContinuousOn He (Ioc 1 (5/3)))
    (v₀ : 0 < Ve (5/3)) (h₀ : 0 < He (5/3)) (tr : Trace p q Ve He R x)
    (checks : Checks c (joinData c Ve He (delta c Ve He)))
    (outer : OuterSource p q Ve He (delta c Ve He) R)
    (hz : Tendsto (outerGap p q Ve He (delta c Ve He)) atBot (𝓝 0))
    (hm : ∀ᶠ y in atBot, p.t y < V (p.A y)) :
    (referenceSurface c Ve He).Qbar < x.Qbar :=
  uniform_seed f c cap hq dq hv hh v₀ h₀ tr checks outer.rate
    (outer_seed f (outer_cont f hq hv hh _) hz hm outer)

end KerrGaps.Sharp
