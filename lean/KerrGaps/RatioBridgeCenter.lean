import KerrGaps.RatioBridgeTime

/-!
# Central comparison data from the projected flow

The normalized tidal flux Y=T/t² tends to 1 in Region.Flow. Its
equation and the geometric equation imply T/V² → 0 without a second
central hypothesis. The strict Buchdahl control ceiling can also be
obtained directly from the mean-density ordering.
-/

noncomputable section
namespace KerrGaps.RatioBridge

open Set Filter Sharp
open scoped Topology

section CentralRate

variable {e de : ℝ → ℝ} {a : ℝ}

/-- Positive logarithmic growth in a left half-line implies decay in the past. -/
theorem decay (he : ContinuousOn e (Iic a))
    (hd : ∀ x < a, HasDerivWithinAt e (de x) (Ici x) x)
    (hp : ∀ x ≤ a, 0 < e x) (hl : ∀ x < a, 3/2*e x ≤ de x) :
    Tendsto e atBot (𝓝 0) := by
  have up (x : ℝ) (hx : x ≤ a) : e x ≤ e a*Real.exp ((x-a)/2) := by
    have h := Comparison.annulus (de := de) (m := 3/2)
      (he.mono (Icc_subset_Iic_self (a := x))) (fun _ hz => hd _ hz.2)
      (fun z hz _ => hl z hz.2) (hp x hx) (right_mem_Icc.mpr hx)
    rw [show (3/2-1)*(a-x) = -((x-a)/2) by ring, Real.exp_neg, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  have ht : Tendsto (fun x => (x-a)/2) atBot atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_le_atBot (2*b+a)] with x hx
    linarith only [hx]
  have hu := (Real.tendsto_exp_atBot.comp ht).const_mul (e a)
  rw [mul_zero] at hu
  apply tendsto_const_nhds.squeeze' hu
  · filter_upwards [eventually_le_atBot a] with x hx using (hp x hx).le
  · filter_upwards [eventually_le_atBot a] with x hx using up x hx

def growth (A Y : ℝ) : ℝ := (4-A*Y-Y^2)/(A*Y)

theorem flux_chain {A T t : ℝ} (ha : 1 < A) (ht : 0 < t) (hT : 0 < T) :
    ((Region.rateT A t T/A)*(A^2-1)-T*(2*A*(Region.rateA A t/A)))/(A^2-1)^2 =
      (growth A (T/t^2)+4*t^2/(A^2-1))*(T/(A^2-1)) := by
  have ha₀ := zero_lt_one.trans ha
  have hd : 0 < A^2-1 := by nlinarith
  unfold Region.rateT Region.rateA growth
  field_simp
  ring

end CentralRate

variable {p : Region.Path} {R : ℝ} (f : Region.Flow p R) (c : Reference)

def flux (p : Region.Path) (x : ℝ) : ℝ := p.T x/(p.A x^2-1)

include f

theorem denom (x : ℝ) (hx : x ≤ R) : 0 < p.A x^2-1 := by nlinarith only [f.low x hx]

theorem flux_center : Tendsto (flux p) atBot (𝓝 0) := by
  have hl : Tendsto (fun x => growth (p.A x) (p.Y x)) atBot (𝓝 (growth 1 1)) :=
    ((tendsto_const_nhds.sub (f.centerA.mul f.centerY)).sub (f.centerY.pow 2)).div
      (f.centerA.mul f.centerY) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((eventually_le_atBot R).and
    (hl.eventually_const_lt (show 3/2 < growth 1 1 by norm_num [growth])))
  have hc : ContinuousOn (flux p) (Iic R) :=
    f.cT.div ((f.ca.pow 2).sub continuousOn_const) (fun x hx => (denom f x hx).ne')
  let de := fun x => (growth (p.A x) (p.Y x)+4*p.t x^2/(p.A x^2-1))*flux p x
  have hp (x : ℝ) (hx : x ≤ a) : 0 < flux p x :=
    div_pos (f.T_pos x (ha x hx).1) (denom f x (ha x hx).1)
  apply decay (de := de) (hc.mono (Iic_subset_Iic.mpr (ha a le_rfl).1)) _ hp
  · intro x hx
    have hd := denom f x (ha x hx.le).1
    exact mul_le_mul_of_nonneg_right ((ha x hx.le).2.le.trans
      (le_add_of_nonneg_right (by positivity))) (hp x hx.le).le
  · intro x hx
    have hr := hx.trans_le (ha a le_rfl).1
    apply ((f.dT x hr).fun_div (((f.da x hr).fun_pow 2).sub_const 1)
      (denom f x hr.le).ne').congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    exact flux_chain (f.low x hr.le) (f.post x hr.le) (f.T_pos x hr.le)

theorem normalized_center :
    Tendsto (fun x => p.T x/(V (p.A x))^2) atBot (𝓝 0) := by
  apply (flux_center f).congr'
  filter_upwards [eventually_le_atBot R] with x hx
  rw [V_square (f.low x hx)]
  rfl

/-! ## Mean-density hypothesis -/

omit f in
/-- E+P ≤ 3z+P in projected variables, including the right traces at jumps. -/
def Mean (p : Region.Path) (R : ℝ) : Prop :=
  ∀ x < R, p.matter x ≤ 3*((1-(p.A x-p.t x)^2)/2)+(p.A x^2-p.t x^2-1)/2

theorem mean_iff : Mean p R ↔ ∀ x < R, p.ℓ x ≤ 2*p.A x-3*p.t x := by
  constructor
  · intro h x hx
    have hm := h x hx
    unfold Region.Path.matter Region.rateA at hm
    apply le_of_mul_le_mul_right _ (f.post x hx.le)
    linarith only [hm]
  · intro h x hx
    unfold Region.Path.matter Region.rateA
    linarith only [mul_le_mul_of_nonneg_right (h x hx) (f.post x hx.le).le]

/-- Comparison for A+1-2t with nonnegative forcing. -/
theorem strict_cap (hm : Mean p R) (x : ℝ) (hx : x ≤ R) : p.t x < s p x/2 := by
  let e := fun y => s p y-2*p.t y
  let k := fun y => (p.A y-2*p.t y-1)/p.A y
  let r := fun y => (2*p.t y*(2*p.A y-3*p.t y-p.ℓ y))/p.A y
  have ce : ContinuousOn e (Iic R) := (cont_s f).sub (f.ct.const_mul 2)
  have ck : ContinuousOn k (Iic R) :=
    ((f.ca.sub (f.ct.const_mul 2)).sub continuousOn_const).div f.ca
      (fun y hy => (f.posA y hy).ne')
  have hlim : Tendsto e atBot (𝓝 2) := by
    simpa [e, s, one_add_one_eq_two] using (f.centerA.add_const 1).sub (f.centert.const_mul 2)
  obtain ⟨a, ha, hp⟩ := ((eventually_le_atBot x).and
    (hlim.eventually_const_lt (show (0:ℝ) < 2 by norm_num))).exists
  have hs : Icc a x ⊆ Iic R := fun _ hz => hz.2.trans hx
  have he : 0 < e x := by
    apply Comparison.positive (r := r) (ce.mono hs) (ck.mono hs) _ _ hp (right_mem_Icc.mpr ha)
    · intro y hy
      have hy' := hy.2.trans_le hx
      convert ((f.da y hy').add_const 1).fun_sub ((f.dt y hy').const_mul 2) using 1
      · rfl
      unfold e k r s Region.rateA
      ring
    · intro y hy
      have hy' := hy.2.trans_le hx
      have h := sub_nonneg.mpr ((mean_iff f).mp hm y hy')
      have ht := f.post y hy'.le
      exact div_nonneg (by positivity) (f.posA y hy'.le).le
  unfold e at he
  linarith only [he]

/-! ## The continuation of the auxiliary dipole to A=1 -/

omit f in
def Bcenter (c : Reference) : ℝ := sSup (c.B '' Ioo (1:ℝ) 3)

omit f in
theorem Bupper : 5/8 ∈ upperBounds (c.B '' Ioo (1:ℝ) 3) := by
  rintro _ ⟨x, hx, rfl⟩
  have hs : 2 < x+1 := by linarith only [hx.1]
  have hu : x+1 < 4 := by linarith only [hx.2]
  exact (Coupling.reference_bounds hs hu c.pos c.root (c.floor _ hx)
    (c.decreasing _ hx) (c.coupling_eq hx)).2.1.le

omit f in
theorem Bnonempty : (c.B '' Ioo (1:ℝ) 3).Nonempty :=
  ⟨_, 2, by norm_num, rfl⟩

omit f in
theorem Bcenter_bound : Bcenter c < 2 :=
  (csSup_le (Bnonempty c) (Bupper c)).trans_lt (by norm_num)

omit f in
theorem Banti : AntitoneOn c.B (Ioo 1 3) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | h
  · rw [he]
  have hs : Icc x y ⊆ Ioo 1 3 := fun _ hz =>
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope c.B c.B' h
    (fun z hz => (c.db z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => c.db z (hs (Ioo_subset_Icc_self hz)))
  have hn := c.decreasing z (hs (Ioo_subset_Icc_self hz))
  rw [he] at hn
  have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hn
  linarith only [hm]

theorem B_limit : Tendsto (fun x => c.B (p.A x)) atBot (𝓝 (Bcenter c)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Bnonempty c) hy
    filter_upwards [eventually_le_atBot R, f.centerA.eventually_lt_const hz.1] with x hx h'
    exact h.trans_le (Banti c (domain f x hx) hz h'.le)
  · intro y hy
    filter_upwards [eventually_le_atBot R] with x hx
    exact lt_of_le_of_lt (le_csSup (show BddAbove (c.B '' Ioo 1 3) from ⟨_, Bupper c⟩)
      (mem_image_of_mem c.B (domain f x hx))) hy

end KerrGaps.RatioBridge
end
