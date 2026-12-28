import KerrGaps.RigidityScale

/-!
# Uniform convergence of enclosed mass in mass units

The sampling points may move with the stellar solution. The proof uses
a finite cover of the *mass* interval, so it works on an unbounded
radius domain and handles an empty central region as well as an
atmosphere. There is no assumption of uniform convergence of the
sampling radii and no assumption on the convergence of stellar surfaces.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- At every intermediate mass fraction there is a moving point where
the proposed limit and the actual masses both approach that fraction. -/
def Samples {α : Type*} (m : ℕ → α → ℝ) (u : α → ℝ) : Prop :=
  ∀ z ∈ Ioo (0 : ℝ) 1, ∃ r : ℕ → α,
    Tendsto (fun n => u (r n)) atTop (𝓝 z) ∧
    Tendsto (fun n => m n (r n)) atTop (𝓝 z)

/-- The hypotheses are expressed using the full radius coordinate.
An extension by zero to negative radii is harmless. -/
structure Profiles {α : Type*} [LinearOrder α] (m : ℕ → α → ℝ) (u : α → ℝ) : Prop where
  mono : ∀ᶠ n in atTop, Monotone (m n)
  target : Monotone u
  bounds : ∀ᶠ n in atTop, ∀ x, m n x ∈ Icc (0 : ℝ) 1
  range : ∀ x, u x ∈ Icc (0 : ℝ) 1

namespace Profiles

variable {α : Type*} [LinearOrder α] {m : ℕ → α → ℝ} {u : α → ℝ}

/-- The two neighboring samples squeeze all radii in a mass band.
At the two ends of the mass range the global bounds replace a sample. -/
theorem band (h : Profiles m u) (hs : Samples m u) {d z : ℝ}
    (hd : 0 < d) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ x, u x ∈ Ioo (z-d) (z+d) → dist (u x) (m n x) < 4*d := by
  have lower : ∀ᶠ n in atTop, ∀ x, z-d < u x → z-3*d < m n x := by
    by_cases hz' : 2*d < z
    · obtain ⟨r,hu,hm⟩ := hs (z-2*d) ⟨by linarith,by linarith only [hd,hz.2]⟩
      filter_upwards [h.mono,hu.eventually_lt_const (show z-2*d < z-d by linarith),
        hm.eventually_const_lt (show z-3*d < z-2*d by linarith)] with n hn hr hs'
      intro x hx
      have hlt : r n < x := h.target.reflect_lt (hr.trans hx)
      exact hs'.trans_le (hn hlt.le)
    · filter_upwards [h.bounds] with n hn
      intro x _
      linarith only [hd,hz',(hn x).1]
  have upper : ∀ᶠ n in atTop, ∀ x, u x < z+d → m n x < z+3*d := by
    by_cases hz' : z+2*d < 1
    · obtain ⟨r,hu,hm⟩ := hs (z+2*d) ⟨by linarith only [hz.1,hd],hz'⟩
      filter_upwards [h.mono,hu.eventually_const_lt (show z+d < z+2*d by linarith),
        hm.eventually_lt_const (show z+2*d < z+3*d by linarith)] with n hn hr hs'
      intro x hx
      have hlt : x < r n := h.target.reflect_lt (hx.trans hr)
      exact (hn hlt.le).trans_lt hs'
    · filter_upwards [h.bounds] with n hn
      intro x _
      linarith only [hd,hz',(hn x).2]
  filter_upwards [lower,upper] with n hl hu
  intro x hx
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hx.1,hu x hx.2],by linarith only [hx.2,hl x hx.1]⟩

/-- Moving sample convergence implies uniform convergence on every
radius at once, including arbitrarily remote parts of the atmosphere. -/
theorem uniform (h : Profiles m u) (hs : Samples m u) :
    TendstoUniformly m u atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by unfold d; positivity
  let U := fun z : Icc (0 : ℝ) 1 => Ioo (z.val-d) (z.val+d)
  have hc : Icc (0 : ℝ) 1 ⊆ ⋃ z, U z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact ⟨sub_lt_self x hd,lt_add_of_pos_right x hd⟩
  obtain ⟨s,hs'⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hc
  have he : ∀ᶠ n in atTop, ∀ z ∈ s, ∀ x, u x ∈ U z → dist (u x) (m n x) < 4*d :=
    (eventually_all_finset s).mpr (fun z _ => h.band hs hd z.property)
  filter_upwards [he] with n hn
  intro x
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs' (h.range x))
  obtain ⟨hz',hx⟩ := mem_iUnion.mp hz
  exact (hn z hz' x hx).trans_eq (by unfold d; ring)

end Profiles

/-- The measured enclosed mass in mass units from y = r/M and h. -/
def fraction (y h : ℝ) : ℝ := y * (1 - h^2) / 2

/-- On each fixed interior time, use the two scalar limits to obtain
a moving sample. No convergence at either end of the time interval
is required. -/
theorem mass_profile {ι : Type*} {m : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    {y h : ℕ → ι → ℝ} {Y H : ι → ℝ}
    (hp : Profiles m u) (hc : Continuous u)
    (href : ∀ z ∈ Ioo (0 : ℝ) 1, ∃ a : ι, u (Y a) = z ∧ fraction (Y a) (H a) = z)
    (hy : ∀ a, Tendsto (fun n => y n a) atTop (𝓝 (Y a)))
    (hh : ∀ a, Tendsto (fun n => h n a) atTop (𝓝 (H a)))
    (hm : ∀ a, ∀ᶠ n in atTop, m n (y n a) = fraction (y n a) (h n a)) :
    TendstoUniformly m u atTop := by
  apply hp.uniform
  intro z hz
  obtain ⟨a,hu,hf⟩ := href z hz
  refine ⟨fun n => y n a,?_,?_⟩
  · rw [← hu]
    exact (hc.tendsto _).comp (hy a)
  · have hl := ((hy a).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hh a).pow 2))).div_const 2
    rw [← hf]
    exact hl.congr' ((hm a).mono fun _ hn => hn.symm)

/-- Uniform sphere in mass units. Radii below zero are assigned zero
mass solely to use a function on all reals. -/
def sphere (r : ℝ) : ℝ := min ((4 * max r 0 / 9)^3) 1

theorem sphere_mono : Monotone sphere := by
  intro x y hxy
  unfold sphere
  refine min_le_min (pow_le_pow_left₀ (by positivity) ?_ _) le_rfl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (by norm_num)) (by norm_num)

theorem sphere_continuous : Continuous sphere :=
  (((continuous_const.mul (continuous_id.max continuous_const)).div_const _).pow _).min
    continuous_const

theorem sphere_bounds (x : ℝ) : sphere x ∈ Icc (0 : ℝ) 1 := by
  unfold sphere
  exact ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩

/-- Every strictly intermediate fraction is attained strictly inside the
limiting radius 9/4. -/
theorem sphere_intermediate {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) (9/4), sphere r = z := by
  have he : sphere 0 = 0 := by norm_num [sphere]
  have hf : sphere (9/4) = 1 := by norm_num [sphere]
  obtain ⟨r,hr,hz'⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 9/4 by norm_num)
    sphere_continuous.continuousOn (show z ∈ Icc (sphere 0) (sphere (9/4)) by
      rw [he,hf]
      exact Ioo_subset_Icc_self hz)
  exact ⟨r,⟨sphere_mono.reflect_lt (by linarith only [he,hz',hz.1]),
    sphere_mono.reflect_lt (by linarith only [hf,hz',hz.2])⟩,hz'⟩

/-- Class B. The remaining geometric inputs consist of convergence at
each *interior* reference radius and the radial metric relation
1−H² = 2(4/9)³r² of the limiting sphere. -/
theorem uniform_sphere_profile
    {m : ℕ → ℝ → ℝ} {y h : ℕ → Ioo (0 : ℝ) (9/4) → ℝ}
    {H : Ioo (0 : ℝ) (9/4) → ℝ}
    (hmono : ∀ᶠ n in atTop, Monotone (m n))
    (hbound : ∀ᶠ n in atTop, ∀ r, m n r ∈ Icc (0 : ℝ) 1)
    (href : ∀ r, 1 - H r ^ 2 = 2 * (4/9 : ℝ)^3 * r.val^2)
    (hy : ∀ r, Tendsto (fun n => y n r) atTop (𝓝 r.val))
    (hh : ∀ r, Tendsto (fun n => h n r) atTop (𝓝 (H r)))
    (hm : ∀ r, ∀ᶠ n in atTop, m n (y n r) = fraction (y n r) (h n r)) :
    TendstoUniformly m sphere atTop := by
  refine mass_profile ⟨hmono,sphere_mono,hbound,sphere_bounds⟩ sphere_continuous ?_ hy hh hm
  intro z hz
  obtain ⟨r,hr,he⟩ := sphere_intermediate hz
  refine ⟨⟨r,hr⟩,he,?_⟩
  have hr' := hr.1.le
  unfold sphere at he
  rw [max_eq_left hr'] at he
  have hval : (4 * r / 9)^3 = z := by
    rcases min_choice ((4 * r / 9)^3) 1 with h | h
    · exact h.symm.trans he
    · exact False.elim (hz.2.ne (he.symm.trans h))
  unfold fraction
  rw [href]
  change r * (2 * (4/9 : ℝ)^3 * r^2) / 2 = z
  rw [← hval]
  ring

/-- If the target still has mass outside a radius, the surfaces of a
converging sequence cannot tend to any smaller radius. -/
theorem radius_exclusion {m : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {r b : ℝ}
    (hm : TendstoUniformly m u atTop) {S : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, ∀ x, S n ≤ x → m n x = 1)
    (hr : u r < 1) (hb : b < r) :
    ¬ Tendsto S atTop (𝓝 b) := by
  intro hS
  have hl := (hm.tendsto_at r).eventually_lt_const hr
  obtain ⟨n,hs',hlt,hn⟩ := (hs.and ((hS.eventually_lt_const hb).and hl)).exists
  exact hn.ne (hs' r hlt.le)

end KerrGaps.Rigidity
