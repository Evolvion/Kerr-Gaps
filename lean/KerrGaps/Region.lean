import KerrGaps.Comparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trapping the projected variables

The rates in the algebraic identities are scaled by A. The trajectory
theorems use right derivatives in logarithmic time, allowing phase joins.
-/

noncomputable section
namespace KerrGaps.Region

open Set Filter
open scoped Topology

def rateA (A t : ℝ) : ℝ := A^2 - 1 - 2*t^2
def rateW (A t W : ℝ) : ℝ := (A + 4*(A-t))*W - W^2 - 4*(A-t)^2
def rateT (A t T : ℝ) : ℝ := 4*t^2 + A*T - T^2/t^2
def damping (A t W T : ℝ) : ℝ := 2*A + 4*(A-t) - 2*W - T/t^2
def lineW (A μ : ℝ) : ℝ := 4 + μ*(A-1)
def lineT (A : ℝ) : ℝ := 46 - 10*A
def costW (A t μ : ℝ) : ℝ := rateW A t (lineW A μ) - μ * rateA A t
def costT (A t : ℝ) : ℝ := rateT A t (lineT A) + 10 * rateA A t

section Local

variable {A t W T μ : ℝ}

theorem damping_bound (hw : 4*(A-t) ≤ W) (ht : 0 ≤ T) :
    damping A t W T ≤ -(W - 2*A) := by
  unfold damping
  linarith only [hw, div_nonneg ht (sq_nonneg t)]

theorem damping_identity (hη : W = (A-t)*(4 + η)) :
    damping A t W T = -(W - 2*A) - (A-t)*η - T/t^2 := by
  unfold damping
  rw [hη]
  ring

/-- At the lower allowed input the W contact factors completely. -/
theorem costW_min_input (A μ : ℝ) :
    costW A (A-1) μ = (A-1)*(4-5*μ+μ*(2-μ)*(A-1)) := by
  unfold costW lineW rateW rateA
  ring

theorem costW_deriv (A t μ : ℝ) :
    HasDerivAt (fun s => costW A s μ) (-4*(lineW A μ - 2*A) - 4*(2-μ)*t) t := by
  have ds := hasDerivAt_id' t
  have dh := (hasDerivAt_const t A).fun_sub ds
  have dw := ((((dh.const_mul 4).const_add A).mul_const (lineW A μ)).sub_const
    ((lineW A μ)^2)).fun_sub ((dh.fun_pow 2).const_mul 4)
  have da := (hasDerivAt_const t (A^2-1)).fun_sub ((ds.fun_pow 2).const_mul 2)
  unfold costW rateW rateA
  convert dw.fun_sub (da.const_mul μ) using 1
  ring

theorem costW_neg (ha : 1 < A) (hu : A < 3) (ht : A-1 ≤ t)
    (hm : 1 < μ) (hm' : μ < 2) (hs : 4-μ-2*μ^2 < 0) : costW A t μ < 0 := by
  have htop : 0 < lineW A μ - 2*A := by
    unfold lineW
    nlinarith only [hm, mul_pos (sub_pos.mpr hm') (sub_pos.mpr hu)]
  have hbase : costW A (A-1) μ < 0 := by
    rw [costW_min_input]
    apply mul_neg_of_pos_of_neg (sub_pos.mpr ha)
    have hpos : 0 < μ*(2-μ)*(3-A) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hm')) (sub_pos.mpr hu)
    linarith only [hs, hpos]
  have hid : costW A t μ = costW A (A-1) μ -
      (t-(A-1))*(4*(lineW A μ-2*A)+2*(2-μ)*(t+A-1)) := by
    unfold costW rateW rateA
    ring
  have hterm : 0 ≤ 4*(lineW A μ-2*A)+2*(2-μ)*(t+A-1) := by
    have h₂ := sub_pos.mpr hm'
    have h₃ : 0 < t+A-1 := by linarith
    positivity
  rw [hid]
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht) hterm)) hbase

theorem costW_sharp (ha : 1 < A) (hu : A < 3) (ht : A-1 ≤ t) :
    costW A t (5931/5000) < 0 :=
  costW_neg ha hu ht (by norm_num) (by norm_num) (by norm_num)

theorem costW_basic (ha : 1 < A) (hu : A < 3) (ht : A-1 ≤ t) :
    costW A t (6/5) < 0 :=
  costW_neg ha hu ht (by norm_num) (by norm_num) (by norm_num)

/-- The electric comparison is a square with the favorable sign. -/
theorem costT_identity (ht : 0 < t) (A : ℝ) :
    costT A t = 126*(A-3) - (4*t^2 - lineT A)^2/t^2 := by
  unfold costT rateT rateA lineT
  field_simp
  ring

theorem costT_neg (hu : A < 3) (ht : 0 < t) : costT A t < 0 := by
  rw [costT_identity ht]
  exact lt_of_le_of_lt (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by linarith)

/-- The input ℓ is the scaled logarithmic derivative of t. -/
theorem normalized_rate (ht : 0 < t) (A T ℓ : ℝ) :
    (rateT A t T * t^2 - T*(2*t*(ℓ*t))) / (t^2)^2 =
      4 + (A - 2*ℓ)*(T/t^2) - (T/t^2)^2 := by
  unfold rateT
  field_simp
  ring

theorem normalized_upper {Y ℓ : ℝ} (hl : -A ≤ ℓ) (hy : 0 ≤ Y) :
    4 + (A - 2*ℓ)*Y - Y^2 ≤ 4 + 3*A*Y - Y^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right hl hy]

/-- On each phase ℓ = h q_p - A. The pressure relation then recovers
the forcing E+P without differentiating a density across an interface. -/
theorem matter_inputs {ℓ E P : ℝ} (ht : 0 < t) (hh : 0 < A-t)
    (he : 0 ≤ E) (hp : 0 ≤ P) (hs : 2*P = A^2 - 1 - t^2)
    (hl : ℓ = (A-t)*((E+3*P)/((A-t)*t)) - A) :
    -A ≤ ℓ ∧ t*(A-t) - rateA A t + ℓ*t = E+P := by
  have hr : ℓ = (E+3*P)/t - A := by rw [hl]; field_simp
  rw [hr]
  constructor
  · linarith only [div_nonneg (show 0 ≤ E+3*P by positivity) ht.le]
  · unfold rateA
    rw [sub_mul ((E+3*P)/t), div_mul_cancel₀ _ ht.ne']
    linarith only [hs]

end Local

/-- Projected trajectories. The function ℓ may have jumps. -/
structure Path where
  A : ℝ → ℝ
  t : ℝ → ℝ
  W : ℝ → ℝ
  T : ℝ → ℝ
  ℓ : ℝ → ℝ

def Path.Y (p : Path) (x : ℝ) : ℝ := p.T x / (p.t x)^2

/-- This is E+P, since the scaled derivative of A-t is z-E. -/
def Path.matter (p : Path) (x : ℝ) : ℝ :=
  p.t x * (p.A x - p.t x) - rateA (p.A x) (p.t x) + p.ℓ x * p.t x

/-- The four projected equations and their regular-center data.
The matter source may vanish on an exterior continuation. -/
structure Flow (p : Path) (R : ℝ) : Prop where
  ca : ContinuousOn p.A (Iic R)
  ct : ContinuousOn p.t (Iic R)
  cw : ContinuousOn p.W (Iic R)
  cT : ContinuousOn p.T (Iic R)
  low : ∀ x ≤ R, 1 < p.A x
  high : ∀ x ≤ R, p.A x < 3
  input : ∀ x ≤ R, p.A x - 1 ≤ p.t x
  matter : ∀ x < R, 0 ≤ p.matter x
  core : ∀ᶠ x in atBot, 0 < p.matter x
  control : ∀ x < R, -p.A x ≤ p.ℓ x
  da : ∀ x < R, HasDerivWithinAt p.A (rateA (p.A x) (p.t x) / p.A x) (Ici x) x
  dt : ∀ x < R, HasDerivWithinAt p.t (p.ℓ x * p.t x / p.A x) (Ici x) x
  dw : ∀ x < R, HasDerivWithinAt p.W (rateW (p.A x) (p.t x) (p.W x) / p.A x) (Ici x) x
  dT : ∀ x < R, HasDerivWithinAt p.T (rateT (p.A x) (p.t x) (p.T x) / p.A x) (Ici x) x
  centerA : Tendsto p.A atBot (𝓝 1)
  centert : Tendsto p.t atBot (𝓝 0)
  centerW : Tendsto p.W atBot (𝓝 4)
  centerY : Tendsto p.Y atBot (𝓝 1)

private theorem from_positive_limit {R l : ℝ} {e k r : ℝ → ℝ}
    (hc : ContinuousOn e (Iic R)) (hk : ContinuousOn k (Iic R))
    (hd : ∀ x < R, HasDerivWithinAt e (k x * e x + r x) (Ici x) x)
    (hz : Tendsto e atBot (𝓝 l)) (hl : 0 < l)
    (hr : ∀ x < R, 0 ≤ r x) : 0 < e R := by
  obtain ⟨a, ha, hp⟩ := ((eventually_le_atBot R).and (hz.eventually_const_lt hl)).exists
  exact Comparison.positive (r := r) (hc.mono Icc_subset_Iic_self)
    (hk.mono Icc_subset_Iic_self) (fun x hx => hd x hx.2) (fun x hx => hr x hx.2)
    hp (right_mem_Icc.mpr ha)

namespace Flow

variable {p : Path} {R : ℝ} (f : Flow p R)

include f

theorem posA (x : ℝ) (hx : x ≤ R) : 0 < p.A x := zero_lt_one.trans (f.low x hx)

theorem post (x : ℝ) (hx : x ≤ R) : 0 < p.t x :=
  (sub_pos.mpr (f.low x hx)).trans_le (f.input x hx)

theorem contY : ContinuousOn p.Y (Iic R) :=
  f.cT.div (f.ct.pow 2) (fun x hx => (pow_pos (f.post x hx) 2).ne')

theorem dY (x : ℝ) (hx : x < R) :
    HasDerivWithinAt p.Y ((4 + (p.A x - 2*p.ℓ x)*p.Y x - p.Y x^2) / p.A x) (Ici x) x := by
  have ht := f.post x hx.le
  have ha := f.posA x hx.le
  unfold Path.Y
  rw [← normalized_rate ht]
  convert (f.dT x hx).fun_div ((f.dt x hx).fun_pow 2) (pow_pos ht 2).ne' using 1
  field_simp
  ring

theorem b_floor {m : ℝ} (hl : m < 2)
    (hr : ∀ x < R, 0 ≤ 2 + (p.A x - 4*p.t x)*m - m^2) :
    m < p.W R - 2*p.A R := by
  let k := fun x => (p.A x - 4*p.t x - (p.W x - 2*p.A x) - m) / p.A x
  let r := fun x => (2 + (p.A x - 4*p.t x)*m - m^2) / p.A x
  have ck : ContinuousOn k (Iic R) :=
    (((f.ca.sub (f.ct.const_mul 4)).sub (f.cw.sub (f.ca.const_mul 2))).sub
      continuousOn_const).div f.ca (fun x hx => (f.posA x hx).ne')
  apply sub_pos.mp
  refine from_positive_limit (e := fun x => p.W x - 2*p.A x - m) (r := r)
    ((f.cw.sub (f.ca.const_mul 2)).sub continuousOn_const) ck ?_
    ((f.centerW.sub (f.centerA.const_mul 2)).sub_const m) (by linarith)
    (fun x hx => div_nonneg (hr x hx) (f.posA x hx.le).le)
  intro x hx
  convert ((f.dw x hx).fun_sub ((f.da x hx).const_mul 2)).sub_const m using 1
  unfold k r rateW rateA
  ring

theorem b_pos : 2*p.A R < p.W R :=
  sub_pos.mp (f.b_floor (by norm_num) (fun _ _ => by norm_num))

theorem dragging : 4*(p.A R - p.t R) < p.W R := by
  let k := fun x => (p.A x - p.W x) / p.A x
  let r := fun x => 4 * p.matter x / p.A x
  have ck : ContinuousOn k (Iic R) :=
    (f.ca.sub f.cw).div f.ca (fun x hx => (f.posA x hx).ne')
  have hz : Tendsto (fun x => p.W x - 4*(p.A x - p.t x)) atBot (𝓝 0) := by
    simpa using f.centerW.sub ((f.centerA.sub f.centert).const_mul 4)
  apply sub_pos.mp
  refine Comparison.from_center (e := fun x => p.W x - 4*(p.A x - p.t x))
    (r := r) (f.cw.sub ((f.ca.sub f.ct).const_mul 4))
    ck ?_ hz ?_ (fun x hx => div_nonneg (mul_nonneg (by norm_num) (f.matter x hx))
      (f.posA x hx.le).le)
  · intro x hx
    convert (f.dw x hx).fun_sub (((f.da x hx).fun_sub (f.dt x hx)).const_mul 4) using 1
    unfold k r Path.matter rateW rateA
    ring
  · have hn := (f.centerA.sub f.centerW).eventually_lt_const (show (1:ℝ)-4 < 0 by norm_num)
    filter_upwards [hn, f.core, eventually_le_atBot R] with x hx hcore hR
    exact ⟨div_nonpos_of_nonpos_of_nonneg hx.le (f.posA x hR).le,
      div_pos (mul_pos (by norm_num) hcore) (f.posA x hR)⟩

theorem T_pos (x : ℝ) (hx : x ≤ R) : 0 < p.T x := by
  let k := fun y => (p.A y - p.Y y) / p.A y
  let r := fun y => 4*p.t y^2/p.A y
  have ck : ContinuousOn k (Iic R) :=
    (f.ca.sub f.contY).div f.ca (fun y hy => (f.posA y hy).ne')
  obtain ⟨a, ha, hp⟩ := ((eventually_le_atBot x).and
    (f.centerY.eventually_const_lt zero_lt_one)).exists
  have hseed : 0 < p.T a := by
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos (f.post a (ha.trans hx)) 2)).mp hp
  refine Comparison.positive (r := r) (f.cT.mono Icc_subset_Iic_self)
    (ck.mono Icc_subset_Iic_self) ?_ ?_ hseed ⟨ha,hx⟩
  · intro y hy
    convert f.dT y hy.2 using 1
    unfold k r Path.Y rateT
    ring
  · intro y hy
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (f.posA y hy.2.le).le

theorem damping_neg :
    damping (p.A R) (p.t R) (p.W R) (p.T R) ≤ -(p.W R - 2*p.A R) ∧
      -(p.W R - 2*p.A R) < 0 :=
  ⟨damping_bound f.dragging.le (f.T_pos R le_rfl).le,
    neg_neg_of_pos (sub_pos.mpr f.b_pos)⟩

/-- An explicit uniform damping constant follows from the same scalar
comparison as b > 0, using the physical inequality t ≤ A. -/
theorem damping_uniform (ht : ∀ x < R, p.t x ≤ p.A x) :
    1/5 < p.W R - 2*p.A R ∧ damping (p.A R) (p.t R) (p.W R) (p.T R) < -(1/5) := by
  have hl : 1/5 < p.W R - 2*p.A R := by
    apply f.b_floor (by norm_num)
    intro x hx
    linarith only [f.high x hx.le, ht x hx]
  exact ⟨hl, f.damping_neg.1.trans_lt (neg_lt_neg hl)⟩

/-- No strict first-order expansion of W is needed. The comparison starts
at a vanishing gap at the infinite past endpoint. -/
theorem W_line {μ : ℝ} (hm : 1 < μ) (hm' : μ < 2) (hs : 4-μ-2*μ^2 < 0) :
    p.W R < lineW (p.A R) μ := by
  let k := fun x => (p.A x + 4*(p.A x - p.t x) - lineW (p.A x) μ - p.W x) / p.A x
  let r := fun x => -costW (p.A x) (p.t x) μ / p.A x
  have cl : ContinuousOn (fun x => lineW (p.A x) μ) (Iic R) :=
    continuousOn_const.add ((f.ca.sub continuousOn_const).const_mul μ)
  have ck : ContinuousOn k (Iic R) :=
    (((f.ca.add ((f.ca.sub f.ct).const_mul 4)).sub cl).sub f.cw).div f.ca
      (fun x hx => (f.posA x hx).ne')
  have lz : Tendsto (fun x => lineW (p.A x) μ) atBot (𝓝 4) := by
    simpa [lineW] using (((f.centerA.sub_const 1).const_mul μ).const_add 4)
  have hz : Tendsto (fun x => lineW (p.A x) μ - p.W x) atBot (𝓝 0) := by
    simpa using lz.sub f.centerW
  have hr (x : ℝ) (hx : x < R) : 0 < r x :=
    div_pos (neg_pos.mpr (costW_neg (f.low x hx.le) (f.high x hx.le)
      (f.input x hx.le) hm hm' hs)) (f.posA x hx.le)
  apply sub_pos.mp
  refine Comparison.from_center (e := fun x => lineW (p.A x) μ - p.W x) (r := r)
    (cl.sub f.cw) ck ?_ hz ?_ (fun x hx => (hr x hx).le)
  · intro x hx
    convert ((((f.da x hx).sub_const 1).const_mul μ).const_add 4).fun_sub (f.dw x hx) using 1
    · rfl
    unfold k r costW rateW
    ring
  · have hn := (((f.centerA.add ((f.centerA.sub f.centert).const_mul 4)).sub lz).sub
      f.centerW).eventually_lt_const (show (1:ℝ)+4*(1-0)-4-4 < 0 by norm_num)
    filter_upwards [hn, eventually_lt_atBot R] with x hx hR
    exact ⟨div_nonpos_of_nonpos_of_nonneg hx.le (f.posA x hR.le).le, hr x hR⟩

theorem W_sharp : p.W R < 4 + 5931/5000*(p.A R-1) :=
  f.W_line (by norm_num) (by norm_num) (by norm_num)

theorem W_basic : p.W R < 4 + 6/5*(p.A R-1) :=
  f.W_line (by norm_num) (by norm_num) (by norm_num)

theorem T_line : p.T R < 46 - 10*p.A R := by
  let k := fun x => (p.A x - (lineT (p.A x) + p.T x)/p.t x^2) / p.A x
  let r := fun x => -costT (p.A x) (p.t x) / p.A x
  have cl : ContinuousOn (fun x => lineT (p.A x)) (Iic R) :=
    continuousOn_const.sub (f.ca.const_mul 10)
  have ck : ContinuousOn k (Iic R) :=
    (f.ca.sub ((cl.add f.cT).div (f.ct.pow 2)
      (fun x hx => (pow_pos (f.post x hx) 2).ne'))).div f.ca (fun x hx => (f.posA x hx).ne')
  have tz : Tendsto p.T atBot (𝓝 0) := by
    have h := f.centerY.mul (f.centert.pow 2)
    rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot R] with x hx
    exact div_mul_cancel₀ _ (pow_pos (f.post x hx) _).ne'
  have hz : Tendsto (fun x => lineT (p.A x) - p.T x) atBot (𝓝 (46-10*1-0)) :=
    (tendsto_const_nhds.sub (f.centerA.const_mul 10)).sub tz
  apply sub_pos.mp
  refine from_positive_limit (e := fun x => lineT (p.A x) - p.T x) (r := r) (cl.sub f.cT)
    ck ?_ hz (by norm_num) ?_
  · intro x hx
    convert ((hasDerivWithinAt_const x (Ici x) 46).fun_sub
      ((f.da x hx).const_mul 10)).fun_sub (f.dT x hx) using 1
    · rfl
    unfold k r costT rateT
    ring
  · intro x hx
    exact div_nonneg (neg_nonneg.mpr (costT_neg (f.high x hx.le) (f.post x hx.le)).le)
      (f.posA x hx.le).le

theorem Y_limit {K : ℝ} (hk : 1 < K) (hs : ∀ x < R, 4 + 3*p.A x*K - K^2 ≤ 0) :
    p.Y R < K := by
  let k := fun x => (3*p.A x - K - p.Y x)/p.A x
  let r := fun x => (K^2 - 3*p.A x*K - 4 + 2*(p.A x+p.ℓ x)*p.Y x)/p.A x
  have ck : ContinuousOn k (Iic R) :=
    (((f.ca.const_mul 3).sub continuousOn_const).sub f.contY).div f.ca
      (fun x hx => (f.posA x hx).ne')
  apply sub_pos.mp
  refine from_positive_limit (e := fun x => K - p.Y x) (r := r)
    (continuousOn_const.sub f.contY) ck ?_ (tendsto_const_nhds.sub f.centerY)
    (sub_pos.mpr hk) ?_
  · intro x hx
    convert (hasDerivWithinAt_const x (Ici x) K).fun_sub (f.dY x hx) using 1
    unfold k r
    ring
  · intro x hx
    have hy : 0 < p.Y x := div_pos (f.T_pos x hx.le) (pow_pos (f.post x hx.le) 2)
    have hℓ : 0 ≤ p.A x + p.ℓ x := by linarith only [f.control x hx]
    exact div_nonneg (add_nonneg (by linarith only [hs x hx]) (by positivity))
      (f.posA x hx.le).le

theorem Y_bound : 0 < p.Y R ∧ p.Y R < 10 := by
  refine ⟨div_pos (f.T_pos R le_rfl) (pow_pos (f.post R le_rfl) 2), f.Y_limit (by norm_num) ?_⟩
  intro x hx
  linarith only [f.high x hx.le]

theorem Y_energy (hc : ∀ x < R, p.A x ≤ 31/20) : p.Y R < 11/2 := by
  apply f.Y_limit (by norm_num)
  intro x hx
  linarith only [hc x hx]

end Flow

/-! ## Coordinates for the polynomial sign checks -/

def beta (A V : ℝ) : ℝ := (A - 1)/V
def rho (t V : ℝ) : ℝ := t/V
def X (A V W : ℝ) : ℝ := (W - 4*(A - V))/V
def theta (A t V T : ℝ) : ℝ := T/(2*(A-V)*t^2)

/-- Local geometry at the same A as the reference vacuum point. -/
structure Geometry (A t V : ℝ) : Prop where
  low : 1 < A
  high : A < 3
  pos : 0 < V
  vac : V^2 = A^2 - 1
  input : A - 1 ≤ t
  cap : t ≤ V

namespace Geometry

variable {A t V W T μ : ℝ} (g : Geometry A t V)

include g

theorem posH : 0 < A-V := by nlinarith only [g.low, g.pos, g.vac]
theorem post : 0 < t := (sub_pos.mpr g.low).trans_le g.input
theorem posβ : 0 < beta A V := div_pos (sub_pos.mpr g.low) g.pos
theorem beta_mul : beta A V * V = A-1 := div_mul_cancel₀ _ g.pos.ne'

theorem beta_product : beta A V * (A+1) = V := by
  unfold beta
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff g.pos.ne').mpr (by nlinarith only [g.vac])

theorem beta_square : beta A V ^ 2 * (A+1) = A-1 := by
  rw [pow_two, mul_assoc, g.beta_product, g.beta_mul]

theorem beta_small : 2 * beta A V ^ 2 < 1 := by
  by_contra! h
  have hl : 0 < A+1 := by linarith [g.low]
  linarith only [mul_le_mul_of_nonneg_right h hl.le, g.beta_square, g.high]

theorem beta_caps : beta A V < 442/625 ∧ beta A V < 707107/1000000 := by
  constructor <;> nlinarith [g.beta_small]

theorem H_beta : (A-V)*(1+beta A V) = 1-beta A V := by
  linarith only [g.beta_product, g.beta_mul]

theorem V_beta : V*(1-beta A V ^ 2) = 2*beta A V := by
  linear_combination -g.beta_product - beta A V * g.beta_mul

theorem compactness : (A-V)*V = 2*beta A V / (1+beta A V)^2 := by
  have hb := g.posβ
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (A-V)*(1+beta A V) * (V*(1+beta A V)) := by ring
    _ = _ := by rw [g.H_beta]; linarith only [g.V_beta]

/-- With dV/dA = A/V this is the derivative of (A-1)/V. -/
theorem beta_slope :
    (V - (A-1)*(A/V))/V^2 = (1-beta A V^2)^2/(4*beta A V) := by
  have hV := g.pos
  have hb := g.posβ
  have hn : V - (A-1)*(A/V) = beta A V := by
    unfold beta
    field_simp
    linarith only [g.vac]
  rw [hn]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = (2*beta A V)^2 := by ring
    _ = _ := by rw [← g.V_beta]; ring

theorem beta_rate :
    (1-beta A V^2)^2/(4*beta A V) * rateA A t = beta A V*(1-2*rho t V^2) := by
  have hV := g.pos
  have hb := g.posβ
  have ha : rateA A t = V^2 - 2*t^2 := by unfold rateA; rw [g.vac]
  have hd : 1-beta A V ^ 2 = 2*beta A V/V :=
    (eq_div_iff hV.ne').mpr (by rw [mul_comm, g.V_beta])
  rw [ha, hd]
  unfold rho
  field_simp
  ring

theorem vacuum_tide (T : ℝ) :
    rho t V^2 * theta A t V T = T/(2*(A-V)*V^2) := by
  have hV := g.pos
  have hH := g.posH
  have ht := g.post
  unfold rho theta
  field_simp

theorem rho_range : beta A V ≤ rho t V ∧ rho t V ≤ 1 :=
  ⟨div_le_div_of_nonneg_right g.input g.pos.le, (div_le_iff₀ g.pos).mpr (by simpa using g.cap)⟩

theorem X_nonneg (hw : 4*(A-t) ≤ W) : 0 ≤ X A V W :=
  div_nonneg (by linarith [g.cap]) g.pos.le

theorem X_upper (hw : W < 4 + μ*(A-1)) :
    X A V W < 4 - (4-μ)*beta A V := by
  apply (div_lt_iff₀ g.pos).mpr
  rw [sub_mul, mul_assoc, g.beta_mul]
  linarith only [hw]

theorem X_lower (hw : 2*A < W) (hb : 17/25 ≤ beta A V) :
    3/2 < 4-beta A V-1/beta A V ∧ 4-beta A V-1/beta A V < X A V W := by
  have hp := g.posβ
  have hu : beta A V < 1 := by linarith [g.beta_caps.1]
  constructor
  · have hpos := mul_pos (show 0 < 2*beta A V-1 by linarith)
      (show 0 < 2-beta A V by linarith)
    field_simp
    linarith only [hpos]
  · have hv : 1 / beta A V * V = A+1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_eq_iff hp.ne').mpr (by rw [mul_comm, g.beta_product])
    apply (lt_div_iff₀ g.pos).mpr
    rw [sub_mul, sub_mul, g.beta_mul, hv]
    linarith

theorem theta_scale (T : ℝ) :
    4*(A-V)*(2*beta A V ^ 2 * rho t V ^ 2 * theta A t V T) =
      T * (1-beta A V ^ 2)^2 := by
  have hV := g.pos
  have hH := g.posH
  have ht := g.post
  have hd : 1-beta A V ^ 2 = 2*beta A V/V :=
    (eq_div_iff hV.ne').mpr (by rw [mul_comm, g.V_beta])
  rw [hd]
  unfold rho theta
  field_simp
  ring

theorem theta_top :
    4*(A-V)*((9-14*beta A V ^ 2)*(1+beta A V)^2) =
      (46-10*A)*(1-beta A V ^ 2)^2 := by
  have he : (46-10*A)*(1-beta A V ^ 2) = 4*(9-14*beta A V ^ 2) := by
    linarith only [g.beta_square]
  calc
    _ = 4*(9-14*beta A V ^ 2)*((A-V)*(1+beta A V))*(1+beta A V) := by ring
    _ = _ := by rw [← he, g.H_beta]; ring

theorem theta_range (ht : 0 < T) (hu : T < 46-10*A) :
    0 < theta A t V T ∧
      2*beta A V ^ 2 * rho t V ^ 2 * theta A t V T < (9-14*beta A V ^ 2)*(1+beta A V)^2 := by
  have hp := g.posH
  have hpt := g.post
  have hb : 0 < 1-beta A V^2 := by linarith only [g.beta_small]
  refine ⟨div_pos ht (by positivity), ?_⟩
  by_contra! he
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(A-V) by positivity)
  rw [g.theta_scale, g.theta_top] at hm
  exact (mul_lt_mul_of_pos_right hu (pow_pos hb 2)).not_ge hm

theorem theta_energy (hb : beta A V < 463/1000) (hy : T/t^2 < 11/2) :
    theta A t V T < 15/2 := by
  have hh : 11/30 < A-V := by
    by_contra! h
    have hp := g.posβ
    have hl := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+beta A V by positivity)
    rw [g.H_beta] at hl
    linarith
  have hq : theta A t V T = (T/t^2)/(2*(A-V)) := by
    have ht := g.post
    have hp := g.posH
    unfold theta
    field_simp
  rw [hq]
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem energy_caps (hc : 104279*A^2 ≤ 499^2) :
    A < 31/20 ∧ beta A V < 463/1000 ∧ V/A < 763/1000 := by
  have ha : A < 3091/2000 := by nlinarith only [hc]
  have hp := zero_lt_one.trans g.low
  refine ⟨by linarith, ?_, ?_⟩
  · by_contra! hn
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 463/1000) hn 2
    have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ A+1 by positivity)
    linarith only [hm, ha, g.beta_square]
  · apply (div_lt_iff₀ hp).mpr
    by_contra! hn
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (763/1000)*A) hn 2
    linarith only [hs, hc, g.vac]

end Geometry

/-- The sign-check domain, including the sharper bounds in the high-β sector. -/
structure Box (β ρ X θ : ℝ) : Prop where
  beta_pos : 0 < β
  beta_sq : 2*β^2 < 1
  beta_basic : β < 442/625
  beta_sharp : β < 707107/1000000
  input : β ≤ ρ ∧ ρ ≤ 1
  slope_nonneg : 0 ≤ X
  slope_basic : X < 4 - 14*β/5
  slope_sharp : X < 4 - (4-5931/5000)*β
  slope_high : 17/25 ≤ β → 3/2 < X
  theta_pos : 0 < θ
  weighted : 2*β^2*ρ^2*θ < (9-14*β^2)*(1+β)^2

namespace Flow

variable {p : Path} {R V : ℝ} (f : Flow p R)

include f

theorem geometry (hv : 0 < V) (hs : V^2 = (p.A R)^2-1) (ht : p.t R ≤ V) :
    Geometry (p.A R) (p.t R) V :=
  ⟨f.low R le_rfl, f.high R le_rfl, hv, hs, f.input R le_rfl, ht⟩

/-- Every sphere with the vacuum comparison data belongs to the domain. -/
theorem box (hv : 0 < V) (hs : V^2 = (p.A R)^2-1) (ht : p.t R ≤ V) :
    Box (beta (p.A R) V) (rho (p.t R) V) (X (p.A R) V (p.W R))
      (theta (p.A R) (p.t R) V (p.T R)) := by
  have g := f.geometry hv hs ht
  have hθ := g.theta_range (f.T_pos R le_rfl) f.T_line
  refine ⟨g.posβ, g.beta_small, g.beta_caps.1, g.beta_caps.2, g.rho_range,
    g.X_nonneg f.dragging.le, ?_, g.X_upper f.W_sharp, ?_, hθ.1, hθ.2⟩
  · linarith only [g.X_upper f.W_basic]
  · intro hb
    exact (g.X_lower f.b_pos hb).1.trans (g.X_lower f.b_pos hb).2

theorem theta_energy (hv : 0 < V) (hs : V^2 = (p.A R)^2-1) (ht : p.t R ≤ V)
    (ha : ∀ x < R, p.A x ≤ 31/20) (hb : beta (p.A R) V < 463/1000) :
    theta (p.A R) (p.t R) V (p.T R) < 15/2 :=
  (f.geometry hv hs ht).theta_energy hb (f.Y_energy ha)

/-- Consequences of the pressure comparison's geometric ceiling. -/
theorem energy_box (hv : 0 < V) (hs : V^2 = (p.A R)^2-1) (ht : p.t R ≤ V)
    (hc : ∀ x ≤ R, 104279*(p.A x)^2 ≤ 499^2) :
    beta (p.A R) V < 463/1000 ∧ V/p.A R < 763/1000 ∧
      theta (p.A R) (p.t R) V (p.T R) < 15/2 := by
  have h := (f.geometry hv hs ht).energy_caps (hc R le_rfl)
  refine ⟨h.2.1, h.2.2, f.theta_energy hv hs ht ?_ h.2.1⟩
  intro x hx
  nlinarith only [hc x hx.le]

end Flow

end KerrGaps.Region
end
