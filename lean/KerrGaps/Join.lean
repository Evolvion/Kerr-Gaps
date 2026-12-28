import KerrGaps.Comparison

/-!
# Joining the two spin comparisons

The two formulas need only agree where they meet. Even if a profile
crosses the joining level infinitely often, nearby secant slopes obey
the same one-sided bound on both closed pieces.
-/

namespace KerrGaps.Join

open Set Filter Comparison
open scoped Topology

variable {a b x y : ℝ} {e k : ℝ → ℝ} {L R : Set ℝ}

/-- The directional derivative on a closed piece controls every sufficiently
short right secant ending on that piece. -/
theorem piece (hL : IsClosed L)
    (hd : x ∈ L → ∃ d ≥ y, HasDerivWithinAt e d (Ici x ∩ L) x)
    {r : ℝ} (hr : r < y) : ∀ᶠ z in 𝓝[>] x, z ∈ L → r < slope e x z := by
  by_cases hx : x ∈ L
  · obtain ⟨d, hg, h⟩ := hd hx
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x ∩ L by simp)).mp
      (h.mono (inter_subset_inter Ioi_subset_Ici_self (Subset.rfl : L ⊆ L)))
    have hlo := ht.eventually_const_lt (hr.trans_le hg)
    rw [nhdsWithin_inter'] at hlo
    exact eventually_inf_principal.mp hlo
  · have hn : ∀ᶠ z in 𝓝[>] x, z ∈ Lᶜ :=
      mem_nhdsWithin_of_mem_nhds (hL.isOpen_compl.mem_nhds hx)
    exact hn.mono fun _ hz h => False.elim (hz h)

/-- A positive gap survives arbitrary changes between two closed regions.
The derivative on either region can differ at their common boundary. -/
theorem positive (hab : a ≤ b) (hL : IsClosed L) (hR : IsClosed R)
    (hcover : Icc a b = L ∪ R) (hc : ContinuousOn e (Icc a b))
    (hk : ContinuousOn k (Icc a b))
    (dl : ∀ x ∈ Ico a b, x ∈ L → ∃ d ≥ k x * e x, HasDerivWithinAt e d (Ici x ∩ L) x)
    (dr : ∀ x ∈ Ico a b, x ∈ R → ∃ d ≥ k x * e x, HasDerivWithinAt e d (Ici x ∩ R) x)
    (ha : 0 < e a) : 0 < e b := by
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hk
  have bound (w : ℝ) (hw : w ∈ Ico a b) (h : 0 < e w) : k z * e w ≤ k w * e w :=
    mul_le_mul_of_nonneg_right (hz (Ico_subset_Icc_self hw)) h.le
  refine (mul_pos ha (Real.exp_pos _)).trans_le
    (annulus_slope (de := fun w => k w * e w) hc ?_ bound ha (right_mem_Icc.mpr hab))
  intro w hw r hr
  have hl := piece hL (dl w hw) hr
  have hu := piece hR (dr w hw) hr
  have hne : ∀ᶠ v in 𝓝[>] w, v ∈ Ioc w b := Ioc_mem_nhdsGT hw.2
  apply Eventually.frequently
  filter_upwards [hne, hl, hu] with v hv h₁ h₂
  have hv' : v ∈ Icc a b := ⟨hw.1.trans hv.1.le, hv.2⟩
  rw [hcover] at hv'
  exact hv'.elim h₁ h₂

/-- Sufficient local data expressed using the two separate formulas.
No finite-crossing assumption or common normal derivative is needed. -/
theorem joined {A u v : ℝ → ℝ} {c : ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hu : ContinuousOn u (Icc a b ∩ A ⁻¹' Iic c))
    (hv : ContinuousOn v (Icc a b ∩ A ⁻¹' Ici c))
    (heq : ∀ x ∈ Icc a b, A x = c → u x = v x)
    (du : ∀ x ∈ Ico a b, A x ≤ c →
      ∃ d ≥ k x * u x, HasDerivWithinAt u d (Ici x ∩ A ⁻¹' Iic c) x)
    (dv : ∀ x ∈ Ico a b, c ≤ A x →
      ∃ d ≥ k x * v x, HasDerivWithinAt v d (Ici x ∩ A ⁻¹' Ici c) x)
    (ha : 0 < if A a ≤ c then u a else v a) :
    0 < if A b ≤ c then u b else v b := by
  let L := Icc a b ∩ A ⁻¹' Iic c
  let R := Icc a b ∩ A ⁻¹' Ici c
  let f := fun t => if A t ≤ c then u t else v t
  have hL : IsClosed L := hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hR : IsClosed R := hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcover : Icc a b = L ∪ R := by
    ext x
    exact ⟨fun hx => (le_total (A x) c).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩),
      fun hx => hx.elim (fun h => h.1) (fun h => h.1)⟩
  have hl : EqOn f u L := fun x hx => ite_eq_left hx.2
  have hr : EqOn f v R := by
    intro x hx
    exact if h : A x ≤ c then (ite_eq_left h).trans (heq x hx.1 (le_antisymm h hx.2)) else ite_eq_right h
  have hc : ContinuousOn f (Icc a b) := by
    rw [hcover]
    exact (hu.congr hl).union_of_isClosed (hv.congr hr) hL hR
  refine positive (e := f) hab hL hR hcover hc hk ?_ ?_ ha
  · intro t ht hx
    obtain ⟨d, hd, hu'⟩ := du t ht hx.2
    rw [hl hx]
    exact ⟨d, hd, (hu'.mono (fun _ hy => ⟨hy.1, hy.2.2⟩)).congr (fun _ hy => hl hy.2) (hl hx)⟩
  · intro t ht hx
    obtain ⟨d, hd, hv'⟩ := dv t ht hx.2
    rw [hr hx]
    exact ⟨d, hd, (hv'.mono (fun _ hy => ⟨hy.1, hy.2.2⟩)).congr (fun _ hy => hr hy.2) (hr hx)⟩

end KerrGaps.Join
