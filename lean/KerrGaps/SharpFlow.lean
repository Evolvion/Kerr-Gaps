import KerrGaps.Coupling
import KerrGaps.Region
import KerrGaps.Spin

/-!
# The uniform comparison on the projected flow

The sign of the electric and dipole deficit is propagated in logarithmic
time. This uses the same right derivatives and coordinates as Region.Flow.
The interval 1<A<5/3 only uses the auxiliary dipole continuation.
-/

noncomputable section
namespace KerrGaps.Sharp

open Set Filter Coupling
open scoped Topology

/-- Uniform dipole and forced quadrupole, parameterized by A. -/
structure Reference where
  B : ℝ → ℝ
  B' : ℝ → ℝ
  Q : ℝ → ℝ
  Q' : ℝ → ℝ
  B₀ : ℝ
  pos : 0 < B₀
  root : B₀^2 + 5*B₀ = 2
  floor : ∀ A ∈ Ioo (1 : ℝ) 3, B₀ ≤ B A
  decreasing : ∀ A ∈ Ioo (1 : ℝ) 3, B' A ≤ 0
  db : ∀ A ∈ Ioo (1 : ℝ) 3, HasDerivAt B (B' A) A
  eqB : ∀ A ∈ Ioo (1 : ℝ) 3,
    Spin.coreFlow A * B' A = 2-(A+2)*B A-(B A)^2
  dq : ∀ A ∈ Ico (5/3 : ℝ) 3, HasDerivWithinAt Q (Q' A) (Ici (5/3)) A
  eqQ : ∀ A ∈ Ico (5/3 : ℝ) 3, Spin.coreFlow A * Q' A =
    -(6+2*B A)*Q A + Spin.source A ((A+1)/2) (B A) ((A+1)^2)

theorem Reference.coupling_eq (c : Reference) {A : ℝ} (h : A ∈ Ioo (1 : ℝ) 3) :
    coreEq (A+1) (c.B A) (c.B' A) := by
  have he := c.eqB A h
  unfold Spin.coreFlow at he
  unfold coreEq
  linarith only [he]

def s (p : Region.Path) (x : ℝ) : ℝ := p.A x + 1
def b (p : Region.Path) (x : ℝ) : ℝ := p.W x - 2*p.A x
def Z (c : Reference) (p : Region.Path) (x : ℝ) : ℝ := b p x - c.B (p.A x)
def damping (p : Region.Path) (x : ℝ) : ℝ :=
  Region.damping (p.A x) (p.t x) (p.W x) (p.T x) / p.A x

variable {p : Region.Path} {R : ℝ} (f : Region.Flow p R) (c : Reference)

include f

theorem restrict {r : ℝ} (hr : r ≤ R) : Region.Flow p r where
  ca := f.ca.mono (Iic_subset_Iic.mpr hr)
  ct := f.ct.mono (Iic_subset_Iic.mpr hr)
  cw := f.cw.mono (Iic_subset_Iic.mpr hr)
  cT := f.cT.mono (Iic_subset_Iic.mpr hr)
  low x hx := f.low x (hx.trans hr)
  high x hx := f.high x (hx.trans hr)
  input x hx := f.input x (hx.trans hr)
  matter x hx := f.matter x (hx.trans_le hr)
  core := f.core
  control x hx := f.control x (hx.trans_le hr)
  da x hx := f.da x (hx.trans_le hr)
  dt x hx := f.dt x (hx.trans_le hr)
  dw x hx := f.dw x (hx.trans_le hr)
  dT x hx := f.dT x (hx.trans_le hr)
  centerA := f.centerA
  centert := f.centert
  centerW := f.centerW
  centerY := f.centerY

theorem domain (x : ℝ) (hx : x ≤ R) : p.A x ∈ Ioo (1 : ℝ) 3 :=
  ⟨f.low x hx, f.high x hx⟩

theorem s_bounds (x : ℝ) (hx : x ≤ R) : 2 < s p x ∧ s p x < 4 := by
  unfold s
  constructor <;> linarith only [f.low x hx, f.high x hx]

theorem s_pos (x : ℝ) (hx : x ≤ R) : 0 < s p x :=
  add_pos (f.posA x hx) zero_lt_one

theorem cont_b : ContinuousOn (b p) (Iic R) := f.cw.sub (f.ca.const_mul 2)
theorem cont_s : ContinuousOn (s p) (Iic R) := f.ca.add continuousOn_const

theorem cont_B : ContinuousOn (fun x => c.B (p.A x)) (Iic R) :=
  fun x hx => (c.db _ (domain f x hx)).continuousAt.comp_continuousWithinAt (f.ca x hx)

theorem cont_Z : ContinuousOn (Z c p) (Iic R) := (cont_b f).sub (cont_B f c)

theorem cont_damping : ContinuousOn (damping p) (Iic R) :=
  ((((f.ca.const_mul 2).add ((f.ca.sub f.ct).const_mul 4)).sub
    (f.cw.const_mul 2)).sub f.contY).div f.ca (fun x hx => (f.posA x hx).ne')

theorem db (x : ℝ) (hx : x < R) :
    HasDerivWithinAt (b p) (bRate (s p x) (p.t x) (b p x) / p.A x) (Ici x) x := by
  convert (f.dw x hx).fun_sub ((f.da x hx).const_mul 2) using 1
  · rfl
  unfold bRate s b Region.rateA Region.rateW
  ring

theorem db_center : Tendsto (b p) atBot (𝓝 2) := by
  convert f.centerW.sub (f.centerA.const_mul 2) using 2
  · rfl
  norm_num

theorem dZ (x : ℝ) (hx : x < R) :
    HasDerivWithinAt (Z c p) (bRate (s p x) (p.t x) (b p x)/p.A x -
      c.B' (p.A x)*(Region.rateA (p.A x) (p.t x)/p.A x)) (Ici x) x :=
  (db f x hx).fun_sub ((c.db _ (domain f x hx.le)).comp_hasDerivWithinAt x (f.da x hx))

/-- The gap to the auxiliary dipole grows from a strictly positive seed.
The contact source may vanish for t=(A+1)/2. -/
theorem dipole_above (hcap : ∀ x < R, p.t x ≤ s p x/2) : 0 < Z c p R := by
  let k := fun x => (p.A x-4*p.t x-b p x-c.B (p.A x))/p.A x
  let r := fun x => (bRate (s p x) (p.t x) (c.B (p.A x)) -
    c.B' (p.A x)*geom (s p x) (p.t x))/p.A x
  have ck : ContinuousOn k (Iic R) :=
    (((f.ca.sub (f.ct.const_mul 4)).sub (cont_b f)).sub (cont_B f c)).div
      f.ca (fun x hx => (f.posA x hx).ne')
  obtain ⟨a, ha, hb⟩ := ((eventually_le_atBot R).and
    ((db_center f).eventually_const_lt (show (5:ℝ)/8 < 2 by norm_num))).exists
  obtain ⟨hs,hu⟩ := s_bounds f a ha
  have ad := domain f a ha
  have hB := (reference_bounds hs hu c.pos c.root (c.floor _ ad)
    (c.decreasing _ ad) (c.coupling_eq ad)).2.1
  have hseed : 0 < Z c p a := sub_pos.mpr (hB.trans hb)
  refine Comparison.positive (r := r) ((cont_Z f c).mono Icc_subset_Iic_self)
    (ck.mono Icc_subset_Iic_self) ?_ ?_ hseed (right_mem_Icc.mpr ha)
  · intro x hx
    convert dZ f c x hx.2 using 1
    unfold k r Z bRate geom s Region.rateA
    ring
  · intro x hx
    have ax := domain f x hx.2.le
    apply div_nonneg _ (f.posA x hx.2.le).le
    rcases (hcap x hx.2).eq_or_lt with he | hl
    · have h := c.coupling_eq ax
      unfold coreEq at h
      rw [he]
      unfold bRate geom s
      linarith only [h]
    · exact (lower_face (c.pos.trans_le (c.floor _ ax)) (c.decreasing _ ax)
        (c.coupling_eq ax) (f.post x hx.2.le) hl).le

/-- The other dipole comparison starts from zero at the infinite past end. -/
theorem dipole_below : b p R < 4/s p R := by
  let k := fun x => (p.A x-4*p.t x-b p x-4/s p x)/p.A x
  let r := fun x => (-4*geom (s p x) (p.t x)/(s p x)^2 -
    bRate (s p x) (p.t x) (4/s p x))/p.A x
  have c4 : ContinuousOn (fun x => 4/s p x) (Iic R) :=
    continuousOn_const.div (cont_s f) (fun x hx => (s_pos f x hx).ne')
  have ck : ContinuousOn k (Iic R) :=
    (((f.ca.sub (f.ct.const_mul 4)).sub (cont_b f)).sub c4).div f.ca
      (fun x hx => (f.posA x hx).ne')
  have l4 : Tendsto (fun x => 4/s p x) atBot (𝓝 2) := by
    convert (tendsto_const_nhds (x := (4 : ℝ))).div (f.centerA.add_const 1)
      (by norm_num) using 2
    · rfl
    norm_num
  have hz : Tendsto (fun x => 4/s p x-b p x) atBot (𝓝 0) := by
    simpa only [sub_self] using l4.sub (db_center f)
  have hr (x : ℝ) (hx : x < R) : 0 < r x := by
    obtain ⟨hs, hu⟩ := s_bounds f x hx.le
    have hl : s p x-2 ≤ p.t x := by unfold s; linarith only [f.input x hx.le]
    exact div_pos (upper_face hs hu hl le_rfl) (f.posA x hx.le)
  apply sub_pos.mp
  refine Comparison.from_center (e := fun x => 4/s p x-b p x) (r := r)
    (c4.sub (cont_b f)) ck ?_ hz ?_ (fun x hx => (hr x hx).le)
  · intro x hx
    have hd := (hasDerivAt_const x (4 : ℝ)).hasDerivWithinAt.fun_div
      ((f.da x hx).add_const 1) (s_pos f x hx.le).ne'
    convert hd.fun_sub (db f x hx) using 1
    · rfl
    unfold k r bRate geom s Region.rateA
    ring
  · have hn := ((((f.centerA.sub (f.centert.const_mul 4)).sub
      (db_center f)).sub l4).eventually_lt_const (show (1:ℝ)-4*0-2-2 < 0 by norm_num))
    filter_upwards [hn, eventually_lt_atBot R] with x hx hR
    exact ⟨div_nonpos_of_nonpos_of_nonneg hx.le (f.posA x hR.le).le, hr x hR⟩

/-! ## The scaled tidal deficit -/

omit f in
/-- Linear coefficient for the gap N/T−1−μZ. Its forcing is exactly C(t)
divided by A, evaluated at the same s, B and Z. -/
def ratioCoeff (s t T z : ℝ) : ℝ :=
  (2*geom s t/s - 4*t^2/s^2*(s^2/T + (1+μ s*z)) - (s-1))/(s-1)

set_option maxHeartbeats 1500000 in
omit f in
private theorem ratio_chain {A t T : ℝ} (hA : 0 < A) (ht : 0 < t) (hT : 0 < T)
    (B B' b : ℝ) :
    let S := A+1
    let z := b-B
    let dA := Region.rateA A t / A
    (2*S*dA*T-S^2*(Region.rateT A t T/A))/T^2 -
      (2*S*dA/8*z + μ S*(bRate S t b/A-B'*dA)) =
      ratioCoeff S t T z * (S^2/T-1-μ S*z) + contactRate S B B' z t/A := by
  intro S z dA
  dsimp only [ratioCoeff, contactRate, geom, μ, bRate, S, z, dA, Region.rateA, Region.rateT]
  rw [add_sub_cancel_right]
  field_simp
  ring

def deficit (c : Reference) (p : Region.Path) (x : ℝ) : ℝ :=
  (s p x)^2/p.T x - 1 - μ (s p x)*Z c p x

theorem cont_deficit : ContinuousOn (deficit c p) (Iic R) :=
  ((((cont_s f).pow 2).div f.cT (fun x hx => (f.T_pos x hx).ne')).sub
    continuousOn_const).sub ((((cont_s f).pow 2).div_const 8).mul (cont_Z f c))

theorem cont_ratioCoeff :
    ContinuousOn (fun x => ratioCoeff (s p x) (p.t x) (p.T x) (Z c p x)) (Iic R) := by
  have cs := cont_s f
  have h₀ (x : ℝ) (hx : x ∈ Iic R) := (s_pos f x hx).ne'
  have h₁ (x : ℝ) (hx : x ∈ Iic R) : s p x-1 ≠ 0 := by
    unfold s
    rw [add_sub_cancel_right]
    exact (f.posA x hx).ne'
  have ca := cs.sub (continuousOn_const (c := (1:ℝ)))
  have cg : ContinuousOn (fun x => geom (s p x) (p.t x)) (Iic R) :=
    ((ca.pow 2).sub continuousOn_const).sub ((f.ct.pow 2).const_mul 2)
  have c₁ := (cg.const_mul 2).div cs h₀
  have c₂ := ((f.ct.pow 2).const_mul 4).div (cs.pow 2)
    (fun x hx => pow_ne_zero 2 (h₀ x hx))
  have c₃ := (cs.pow 2).div f.cT (fun x hx => (f.T_pos x hx).ne')
  have c₄ : ContinuousOn (fun x => 1+μ (s p x)*Z c p x) (Iic R) :=
    continuousOn_const.add (((cs.pow 2).div_const 8).mul (cont_Z f c))
  exact ((c₁.sub (c₂.mul (c₃.add c₄))).sub ca).div ca h₁

theorem d_deficit (x : ℝ) (hx : x < R) :
    HasDerivWithinAt (deficit c p)
      (ratioCoeff (s p x) (p.t x) (p.T x) (Z c p x) * deficit c p x +
        contactRate (s p x) (c.B (p.A x)) (c.B' (p.A x)) (Z c p x) (p.t x) / p.A x)
      (Ici x) x := by
  have h₂ := ((f.da x hx).add_const 1).fun_pow 2
  have hd := ((h₂.fun_div (f.dT x hx) (f.T_pos x hx.le).ne').sub_const 1).fun_sub
    ((h₂.div_const 8).fun_mul (dZ f c x hx))
  apply hd.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact ratio_chain (f.posA x hx.le) (f.post x hx.le) (f.T_pos x hx.le)
    (c.B (p.A x)) (c.B' (p.A x)) (b p x)

theorem T_center : Tendsto p.T atBot (𝓝 0) := by
  have h := f.centerY.mul (f.centert.pow 2)
  rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot R] with x hx
  exact div_mul_cancel₀ _ (pow_pos (f.post x hx) 2).ne'

theorem joint (hcap : ∀ x < R, p.t x ≤ s p x/2) :
    (s p R)^2/8 * Z c p R < (s p R)^2/p.T R - 1 := by
  have above (x : ℝ) (hx : x ≤ R) : 0 < Z c p x :=
    dipole_above (restrict f hx) c (fun y hy => hcap y (hy.trans_le hx))
  have below (x : ℝ) (hx : x ≤ R) : c.B (p.A x) + Z c p x < 4/s p x := by
    unfold Z
    rw [add_sub_cancel]
    exact dipole_below (restrict f hx)
  obtain ⟨a, ha, hT⟩ := ((eventually_le_atBot R).and
    ((T_center f).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have seed : 0 < deficit c p a := by
    obtain ⟨hs,hu⟩ := s_bounds f a ha
    have hc := (c.pos.trans_le (c.floor _ (domain f a ha)))
    have hZ : Z c p a < 2 := by
      have h₂ := (div_lt_iff₀ (s_pos f a ha)).mpr (show 4 < 2*s p a by linarith)
      linarith only [hc, (below a ha).trans h₂]
    have hm := (mu_bounds (s_pos f a ha) hu).2
    have hh := mul_lt_mul_of_pos_right hm (above a ha)
    have hN : 8 < (s p a)^2 / p.T a := by
      apply (lt_div_iff₀ (f.T_pos a ha)).mpr
      nlinarith only [hT, hs]
    unfold deficit
    linarith only [hN,hZ,hh]
  let r := fun x => contactRate (s p x) (c.B (p.A x)) (c.B' (p.A x))
    (Z c p x) (p.t x) / p.A x
  apply sub_pos.mp
  refine Comparison.positive (r := r) ((cont_deficit f c).mono Icc_subset_Iic_self)
    ((cont_ratioCoeff f c).mono Icc_subset_Iic_self)
    (fun x hx => d_deficit f c x hx.2) ?_ seed (right_mem_Icc.mpr ha)
  intro x hx
  have ax := domain f x hx.2.le
  obtain ⟨hs,hu⟩ := s_bounds f x hx.2.le
  have hs₀ := s_pos f x hx.2.le
  obtain ⟨hl, hm, hd⟩ := reference_bounds hs hu c.pos c.root (c.floor _ ax)
    (c.decreasing _ ax) (c.coupling_eq ax)
  apply div_nonneg _ (f.posA x hx.2.le).le
  apply le_trans _ (transport hs₀ hu hm (c.decreasing _ ax) hd (f.post x hx.2.le)
    (hcap x hx.2))
  rw [ceiling_identity hs₀ hu (c.coupling_eq ax)]
  exact (mul_pos (mul_pos (mu_bounds hs₀ hu).1 (above x hx.2.le))
    (ceiling_bracket hs₀ hu hl (above x hx.2.le) (below x hx.2.le))).le

end KerrGaps.Sharp
