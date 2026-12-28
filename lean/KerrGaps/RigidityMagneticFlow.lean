import KerrGaps.RigidityMagneticBounds

/-!
# Magnetic projected solutions

Both signed quadrupole equations preserve [1/4,5]. The eventual
condition below follows from the regular central value or the positive
stationary root on the singular uniform core. Only right derivatives
are used, so density jumps do not require a separate calculation.
-/

noncomputable section
namespace KerrGaps.Rigidity.Magnetic

open Set Filter Sharp Sharp.Exterior
open Bridge (Data vacuum_geometry)
open scoped Topology

structure Motion (σ : ℝ) (A t b : ℝ → ℝ) (r : ℝ) : Prop where
  cont : ContinuousOn b (Iic r)
  deriv : ∀ x < r, HasDerivWithinAt b
    ((Law.axial σ (5+σ)).eval (A x) (t x) (b x)) (Ici x) x
  seed : ∀ᶠ x in atBot, b x ∈ Icc (1/4 : ℝ) 5

variable {σ r x : ℝ} {A t b : ℝ → ℝ}

theorem Motion.regular (hs : State σ) (hc : ContinuousOn b (Iic r))
    (hd : ∀ x < r, HasDerivWithinAt b
      ((Law.axial σ (5+σ)).eval (A x) (t x) (b x)) (Ici x) x)
    (hz : Tendsto b atBot (𝓝 (2+σ))) : Motion σ A t b r := by
  refine ⟨hc,hd,hz.eventually (Icc_mem_nhds ?_ ?_)⟩ <;> rcases hs with rfl | rfl <;> norm_num

theorem Motion.singular (hs : State σ) (hc : ContinuousOn b (Iic r))
    (hd : ∀ x < r, HasDerivWithinAt b
      ((Law.axial σ (5+σ)).eval (A x) (t x) (b x)) (Ici x) x)
    {u : ℝ} (hz : Tendsto b atBot (𝓝 u)) (hu : 0 < u)
    (he : (Law.axial σ (5+σ)).eval 3 2 u = 0) : Motion σ A t b r := by
  rw [Law.axial_eq] at he
  refine ⟨hc,hd,hz.eventually (Icc_mem_nhds ?_ ?_)⟩ <;>
    rcases hs with rfl | rfl <;> nlinarith

theorem Motion.range (h : Motion σ A t b r) (hs : State σ)
    (ha : ∀ z ≤ r, A z ∈ Icc (1 : ℝ) 3)
    (ht : ∀ z ≤ r, t z ∈ Icc 0 (A z)) (hx : x ≤ r) :
    b x ∈ Icc (1/4 : ℝ) 5 := by
  obtain ⟨y,hy,h₁,h₂⟩ := ((eventually_le_atBot x).and h.seed).exists
  have hc : ContinuousOn b (Icc y x) :=
    h.cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hx))
  let db := fun z => (Law.axial σ (5+σ)).eval (A z) (t z) (b z)
  have hd (z : ℝ) (hz : z ∈ Ico y x) : HasDerivWithinAt b (db z) (Ici z) z :=
    h.deriv z (hz.2.trans_le hx)
  constructor
  · apply neg_le_neg_iff.mp
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := fun z => -db z)
      (B := fun _ => -(1/4)) (B' := fun _ => 0) hc.neg (fun z hz => (hd z hz).neg)
      (neg_le_neg h₁) (fun z => hasDerivAt_const z (-(1/4))) ?_ (right_mem_Icc.mpr hy)
    intro z hz he
    have hz' := hz.2.le.trans hx
    have hA := ha z hz'
    have hT := ht z hz'
    change -b z = -(1/4) at he
    unfold db
    rw [Law.axial_eq,neg_inj.mp he]
    apply neg_neg_of_pos
    apply div_pos _ (zero_lt_one.trans_le hA.1)
    rcases hs with rfl | rfl <;> linarith only [hA.1,hA.2,hT.1,hT.2]
  · refine image_le_of_deriv_right_lt_deriv_boundary (f' := db)
      (B := fun _ => 5) (B' := fun _ => 0) hc hd h₂
      (fun z => hasDerivAt_const z 5) ?_ (right_mem_Icc.mpr hy)
    intro z hz he
    have hz' := hz.2.le.trans hx
    have hA := ha z hz'
    have hT := ht z hz'
    unfold db
    rw [Law.axial_eq,he]
    apply div_neg_of_neg_of_pos _ (zero_lt_one.trans_le hA.1)
    rcases hs with rfl | rfl <;> linarith only [hA.1,hA.2,hT.1,hT.2]

theorem Motion.solution (h : Motion σ A t b r) (hs : State σ)
    (ha : ∀ z ≤ r, A z ∈ Icc (1 : ℝ) 3)
    (ht : ∀ z ≤ r, t z ∈ Icc 0 (A z)) (hr : 0 ≤ r) :
    (Law.axial σ (5+σ)).Solution A t b 5 where
  cont := h.cont.mono (Iic_subset_Iic.mpr hr)
  deriv x hx := h.deriv x (hx.trans_le hr)
  range x hx := by
    obtain ⟨l,u⟩ := h.range hs ha ht (hx.trans hr)
    exact ⟨le_trans (by norm_num : (0 : ℝ) ≤ 1/4) l,u⟩

variable {p : Region.Path} {q : ℝ → ℝ} {c : Reference}

/-- The bound on t follows from the ceiling used for the spin sequence. -/
theorem geometry (f : Data c p q r) :
    (∀ x ≤ r, p.A x ∈ Icc (1 : ℝ) 3) ∧ (∀ x ≤ r, p.t x ∈ Icc 0 (p.A x)) := by
  refine ⟨fun z hz => ⟨(f.flow.low z hz).le,(f.flow.high z hz).le⟩,?_⟩
  intro z hz
  have h : p.t z ≤ V (p.A z) := by
    rcases le_total z 0 with l|u
    · exact f.past.vacuum z l
    · exact f.cap z ⟨u,hz⟩
  exact ⟨(f.flow.post z hz).le, h.trans (sub_pos.mp (H_pos (f.flow.low z hz))).le⟩

theorem Motion.pos (h : Motion σ p.A p.t b r) (hs : State σ)
    (f : Data c p q r) (hx : x ≤ r) : 0 < b x :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
    (h.range hs (geometry f).1 (geometry f).2 hx).1

theorem Motion.observed_cont (h : Motion σ p.A p.t b r) (hs : State σ)
    (f : Data c p q r) : ContinuousOn (observed σ p b) (Iic r) := by
  have hg : ContinuousOn (fun z => grow σ (p.A z)) (Iic r) :=
    fun z hz => (grow_deriv hs (f.flow.low z hz)).continuousAt.comp_continuousWithinAt_of_eq
      (f.flow.ca z hz) rfl
  have hk : ContinuousOn (fun z => coeff (p.A z)) (Iic r) :=
    fun z hz => (coeff_deriv (f.flow.low z hz)).continuousAt.comp_continuousWithinAt_of_eq
      (f.flow.ca z hz) rfl
  have hd : ContinuousOn (fun z => D (p.A z)) (Iic r) :=
    fun z hz => (D_deriv (f.flow.low z hz)).continuousAt.comp_continuousWithinAt_of_eq
      (f.flow.ca z hz) rfl
  exact (h.cont.sub hg).div (hd.add (hk.mul (h.cont.sub hg)))
    (fun z hz => (denominator hs (f.flow.low z hz) (h.pos hs f hz).le).ne')

end KerrGaps.Rigidity.Magnetic
end
