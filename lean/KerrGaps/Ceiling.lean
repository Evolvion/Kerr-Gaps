import KerrGaps.Axial
import KerrGaps.Comparison

/-!
# Increasing ceilings

A reference descending from U is allowed to have Δ = 0 at U. We only
differentiate below U. The comparison uses the one-sided endpoint value
of H and therefore does not require the singular coefficient to be integrable.
-/

namespace KerrGaps.Ceiling

open Set Axial Comparison

variable {σ n A U s B : ℝ}

/-- The two sign families have different minimum allowed n. -/
theorem K_pos (hn : 0 < n) (hσ : σ = 1 ∨ (σ = -1 ∧ 4 ≤ n))
    (hB : 0 < B) (hA : A ≤ 3) (hs : 0 < s) (hsa : s < A) :
    0 < K σ n A B s := by
  unfold K
  rcases hσ with h | ⟨h, hn'⟩
  · rw [h]
    linarith only [div_pos hn hB, hB, hs, hsa]
  · have lower : 4 ≤ n/B + B := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hB]
      nlinarith only [hn', sq_nonneg (B - 2)]
    rw [h]
    linarith only [lower, hsa, hA]

/-- At the inner contact s = 2 and A = 3, the equilibrium equation
sets H to zero in either sign convention. -/
theorem inner_H (hσ : σ^2 = 1) (hB : 0 < B)
    (hroot : n = B^2 + (3+2*σ)*B) : H σ n 3 B 2 = 0 := by
  have hd : n/B = B+(3+2*σ) := (div_eq_iff hB.ne').mpr (by rw [hroot]; ring)
  unfold H
  rw [hd]
  nlinarith only [hσ]

/-- At all points strictly below a nonnegative incoming endpoint,
the sign test on a nondecreasing ceiling follows from the reference ODE. -/
theorem H_pos {B s dB ds : ℝ → ℝ} (hAU : A < U) (hu : U ≤ 3)
    (hn : 0 < n) (hσ : σ = 1 ∨ (σ = -1 ∧ 4 ≤ n))
    (hlim : 0 ≤ H σ n U (B U) (s U))
    (hcont : ContinuousOn (fun x => H σ n x (B x) (s x)) (Icc A U))
    (hB : ∀ x ∈ Ico A U, 0 < B x ∧ HasDerivAt B (dB x) x)
    (hs : ∀ x ∈ Ico A U, 0 < s x ∧ s x < x ∧ 0 ≤ ds x ∧ HasDerivAt s (ds x) x)
    (hdelta : ∀ x ∈ Ico A U, 0 < delta x (s x))
    (hzero : ∀ x ∈ Ico A U, contact σ n x (B x) (dB x) (s x) = 0) :
    0 < H σ n A (B A) (s A) := by
  have hsq : σ^2 = 1 := by rcases hσ with h | ⟨h,_⟩ <;> norm_num [h]
  let d := fun x => (1+n/(B x)^2) * (B x * H σ n x (B x) (s x) / delta x (s x)) -
    K σ n x (B x) (s x) / s x - ds x * delta x (s x) / (s x)^2
  refine positive_before (e := fun x => H σ n x (B x) (s x)) (de := d) hAU hcont ?_ ?_ hlim
  · intro x hx
    obtain ⟨hp, hdb⟩ := hB x hx
    obtain ⟨hp', _, _, hds⟩ := hs x hx
    exact (ceiling_transport hdb hds hsq hp hp' (hdelta x hx) (hzero x hx)).hasDerivWithinAt
  · intro x hx hneg
    obtain ⟨hp, _⟩ := hB x hx
    obtain ⟨hp', hsa, hds, _⟩ := hs x hx
    have hg := hdelta x hx
    have h₀ : (1+n/(B x)^2) * (B x * H σ n x (B x) (s x) / delta x (s x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le hneg) hg.le)
    have h₁ := div_pos (K_pos hn hσ hp (hx.2.le.trans hu) hp' hsa) hp'
    have h₂ : 0 ≤ ds x * delta x (s x) / (s x)^2 := by positivity
    unfold d
    linarith only [h₀, h₁, h₂]

/-- The uniform ceiling has a positive denominator below the endpoint. -/
theorem uniform_delta (hl : 1 < A) (hu : A < 3) :
    delta A ((A+1)/2) = (3-A)*(A+1)/2 ∧ 0 < delta A ((A+1)/2) := by
  have he : delta A ((A+1)/2) = (3-A)*(A+1)/2 := by unfold delta; ring
  exact ⟨he, he.symm ▸ (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))⟩

theorem vacuum_delta (hs : 0 < s) (hv : s^2 = A^2-1) :
    delta A s = s^2 ∧ 0 < delta A s := by
  unfold delta
  constructor <;> linarith only [hv, pow_pos hs 2]

end KerrGaps.Ceiling
