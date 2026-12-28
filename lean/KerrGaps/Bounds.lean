import KerrGaps.Axial
import KerrGaps.Comparison
import KerrGaps.Vacuum

/-!
# From a comparison curve to ordered observables

The hypotheses specify a reduced stellar solution, the local data of
the reference curve and the regular-center limits. They do not assume
a bound on the final observable or monotonicity of the stellar A.
-/

noncomputable section
namespace KerrGaps.Bounds

open Set Filter Axial Comparison
open scoped Topology

/-- A solution on the whole past of a common exterior sphere.
Use right derivatives to allow joins of fluid layers. -/
structure Flow (σ n R : ℝ) (A b t : ℝ → ℝ) : Prop where
  contA : ContinuousOn A (Iic R)
  contb : ContinuousOn b (Iic R)
  contt : ContinuousOn t (Iic R)
  posA : ∀ x ≤ R, 0 < A x
  posb : ∀ x ≤ R, 0 < b x
  post : ∀ x ≤ R, 0 ≤ t x
  dA : ∀ x < R, HasDerivWithinAt A (-delta (A x) (t x) / A x) (Ici x) x
  db : ∀ x < R, HasDerivWithinAt b (rate σ n (A x) (b x) (t x) / A x) (Ici x) x

/-- A contact reference, specified solely at the values of A visited
by the solution. The two alternatives encode a free arc and a ceiling. -/
structure Reference (σ n R : ℝ) (A t B dB s : ℝ → ℝ) : Prop where
  pos : ∀ x ≤ R, 0 < B (A x)
  slope : ∀ x ≤ R, HasDerivAt B (dB (A x)) (A x)
  active : ∀ x < R, 0 < s (A x) ∧ 0 < delta (A x) (s (A x)) ∧
    contact σ n (A x) (B (A x)) (dB (A x)) (s (A x)) = 0
  opt : ∀ x < R, H σ n (A x) (B (A x)) (s (A x)) = 0 ∨
    (0 ≤ H σ n (A x) (B (A x)) (s (A x)) ∧ t x ≤ s (A x))

variable {σ n R : ℝ} {A b t B dB s : ℝ → ℝ}

/-- The differential equation for a signed difference of two actual functions.
In particular the chain rule remains valid at a turning point of A. -/
theorem derivative (h : Flow σ n R A b t) {x : ℝ} (hx : x < R)
    (hs : HasDerivAt B (dB (A x)) (A x)) :
    HasDerivWithinAt (fun y => σ * (b y - B (A y)))
      (((2*σ-1)*A x - 4*σ*t x - b x - B (A x)) / A x * (σ * (b x - B (A x))) +
        contact σ n (A x) (B (A x)) (dB (A x)) (t x) / A x) (Ici x) x := by
  rw [← gap_identity_div]
  exact ((h.db x hx).fun_sub (hs.comp_hasDerivWithinAt x (h.dA x hx))).const_mul σ

/-- A positive gap at any starting sphere gives strict separation at R. -/
theorem signed_gap (hσ : σ^2 = 1) (h : Flow σ n R A b t)
    (r : Reference σ n R A t B dB s)
    {a : ℝ} (ha : a ≤ R) (seed : 0 < σ * (b a - B (A a))) :
    0 < σ * (b R - B (A R)) := by
  let k := fun x => ((2*σ-1)*A x - 4*σ*t x - b x - B (A x)) / A x
  let u := fun x => contact σ n (A x) (B (A x)) (dB (A x)) (t x) / A x
  have ca := h.contA.mono (Icc_subset_Iic_self (a := a))
  have cb := h.contb.mono (Icc_subset_Iic_self (a := a))
  have ct := h.contt.mono (Icc_subset_Iic_self (a := a))
  have cB : ContinuousOn (fun x => B (A x)) (Icc a R) :=
    fun x hx => (r.slope x hx.2).continuousAt.comp_continuousWithinAt (ca x hx)
  have ck : ContinuousOn k (Icc a R) :=
    ((((ca.const_mul (2*σ-1)).sub (ct.const_mul (4*σ))).sub cb).sub cB).div ca
      (fun x hx => (h.posA x hx.2).ne')
  have hu (x : ℝ) (hx : x ∈ Ico a R) : 0 ≤ u x := by
    obtain ⟨hs, hd, hc⟩ := r.active x hx.2
    exact div_nonneg
      (contact_nonneg hσ (r.pos x hx.2.le) hs hd hc (h.post x hx.2.le) (r.opt x hx.2))
      (h.posA x hx.2.le).le
  exact positive (r := u) ((cb.sub cB).const_mul σ) ck
    (fun x hx => derivative h hx.2 (r.slope x hx.2.le)) hu seed (right_mem_Icc.mpr ha)

/-- Two first-order limits at the center provide an actual starting sphere. -/
theorem seed_of_limits {V : ℝ → ℝ} {b₀ l : ℝ}
    (hv : ∀ᶠ x in atBot, 0 < V x)
    (hc : Tendsto (fun x => (b x - b₀) / V x) atBot (𝓝 0))
    (hf : Tendsto (fun x => (B (A x) - b₀) / V x) atBot (𝓝 l))
    (hl : 0 < σ * (0-l)) (R : ℝ) :
    ∃ a ≤ R, 0 < σ * (b a - B (A a)) := by
  have hg := ((hc.sub hf).const_mul σ).eventually_const_lt hl
  obtain ⟨a, ha, hp, hj⟩ := ((eventually_le_atBot R).and (hv.and hg)).exists
  change 0 < σ * ((b a - b₀) / V a - (B (A a) - b₀) / V a) at hj
  rw [← sub_div, sub_sub_sub_cancel_right, ← mul_div_assoc] at hj
  exact ⟨a, ha, by simpa only [zero_mul] using (lt_div_iff₀ hp).mp hj⟩

/-- Strict ordering for all the signed magnetic responses and for the
dipole coefficient. The inputs G,F,bG,bF refer to one common vacuum sphere. -/
theorem signed_response (hσ : σ^2 = 1) (h : Flow σ n R A b t)
    (r : Reference σ n R A t B dB s) {V : ℝ → ℝ} {b₀ l : ℝ}
    (hv : ∀ᶠ x in atBot, 0 < V x)
    (hc : Tendsto (fun x => (b x - b₀) / V x) atBot (𝓝 0))
    (hf : Tendsto (fun x => (B (A x) - b₀) / V x) atBot (𝓝 l))
    (hl : 0 < σ * (0-l)) {G F bG bF : ℝ}
    (hG : 0 < G) (hF : 0 < F) (hn : bF < 0) (hw : bF < bG) :
    σ * Vacuum.readout G F bG bF (B (A R)) < σ * Vacuum.readout G F bG bF (b R) := by
  obtain ⟨_, ha, hs⟩ := seed_of_limits hv hc hf hl R
  exact Vacuum.signed_readout_lt hG hF hn hw (r.pos R le_rfl) (h.posb R le_rfl)
    (signed_gap hσ h r ha hs)

end KerrGaps.Bounds
