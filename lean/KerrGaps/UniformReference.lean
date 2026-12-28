import KerrGaps.UniformStationary
import KerrGaps.SharpEstimates

/-!
# An explicit bounded reference for the two sharp comparisons

The series define actual functions on the whole required interval,
including the auxiliary dipole continuation. The interface with the
integer certificates is the differential equation, not an identification
of the two sets of coefficients.
-/

noncomputable section
namespace KerrGaps.Sharp.Power
open Set Tube

def profile (p : Seq) (A : ℝ) : ℝ := series p (coord A)
def gradient (p : Seq) (A : ℝ) : ℝ := -slope p (coord A)/4

theorem profile_deriv {p : Seq} {M : ℝ} (h : Major p M)
    {A : ℝ} (hx : |coord A| < 1/2) :
    HasDerivAt (profile p) (gradient p A) A := by
  have hd : HasDerivAt coord (-1/4) A := ((hasDerivAt_id' A).const_sub 3).div_const 4
  apply (((h.regular hx).1).comp A hd).congr_deriv
  unfold gradient
  ring

theorem valid {A : ℝ} (h : A ∈ Ioo (1:ℝ) 3) : |coord A| < 1/2 := by
  rw [abs_lt,coord]
  constructor <;> linarith only [h.1,h.2]

theorem scale_rate (p : Seq) (A : ℝ) :
    Spin.coreFlow A * gradient p A =
      2*coord A*(1-coord A)*slope p (coord A) := by
  unfold Spin.coreFlow gradient coord
  ring

/-- The uniform solution selected at A = 3. -/
def star : Reference where
  B := profile bSeq
  B' := gradient bSeq
  Q := profile qSeq
  Q' := gradient qSeq
  B₀ := root
  pos := root_pos
  root := root_sq
  floor A ha := b_floor (by rw [coord]; linarith only [ha.2])
    (by rw [coord]; linarith only [ha.1])
  decreasing A ha := by
    have hu : coord A < 1/2 := (le_abs_self _).trans_lt (valid ha)
    have hl : 0 < coord A := by rw [coord]; linarith only [ha.2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (b_increasing hl hu)) (by norm_num)
  db _ ha := profile_deriv b_major (valid ha)
  eqB A ha := by
    rw [scale_rate, b_equation (valid ha), show 5-4*coord A = A+2 by rw [coord]; ring]
    rfl
  dq _ ha := (profile_deriv q_major (valid (interior ha))).hasDerivWithinAt
  eqQ A ha := by
    rw [scale_rate,q_equation (valid (interior ha))]
    congr 1
    change force (coord A) (profile bSeq A) = _
    apply (div_eq_iff (by norm_num : (3:ℝ) ≠ 0)).mpr
    rw [mul_comm _ (3:ℝ)]
    exact (s_identity (interior ha).1 _).symm

theorem bounded : Tube.Bounded star := by
  have hc : ContinuousOn (fun A => |profile qSeq A|) (Icc (5/3 : ℝ) 3) := by
    apply ContinuousOn.abs
    intro A h
    apply (profile_deriv q_major _).continuousAt.continuousWithinAt
    rw [abs_lt,coord]
    constructor <;> linarith only [h.1,h.2]
  obtain ⟨A,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  exact ⟨|profile qSeq A|,fun _ h => ha (Ico_subset_Icc_self h)⟩

end KerrGaps.Sharp.Power
