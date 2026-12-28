import KerrGaps.HartleBounds

/-!
# Pressure excess in the same clock as the spin comparison

Near the center the derivative of the polynomial pressure curve exceeds
two. There the unscaled excess is decreasing wherever positive. Later
we use an exponential weight. No central limit of P/z is required.
-/

noncomputable section
namespace KerrGaps.Hartle.Star

open Set Filter Pressure Pressure.Certificate
open scoped Topology

/-- Dominant energy on the outgoing side of each phase. -/
def Dominant (s : Star) :=
  ∀ x < s.stop, s.f.d.P (s.u x) ≤ s.E (s.u x)

namespace Barrier

def curve (z : ℝ) := Pb z (psi (4*z))
def gradient (z : ℝ) := Pb' z (psi (4*z)) (psiOf (diff witness) (4*z))
def change (z E P : ℝ) := 2*P-(E+P)*Pressure.slope z P-gradient z*(E-z)

theorem derivative (z : ℝ) : HasDerivAt curve (gradient z) z := by
  apply ((hasDerivAt_id' z).mul ((psi_deriv witness (4*z)).comp z
    ((hasDerivAt_id' z).const_mul 4))).congr_deriv
  simp only [gradient, Pb', Function.comp_apply,psi]
  ring

theorem gradient_cont : ContinuousAt gradient 0 := by
  have g : ContinuousAt (fun z : ℝ => 4*z) 0 := continuousAt_const.mul continuousAt_id
  exact ((psi_deriv witness _).continuousAt.comp g).add
    (g.mul ((psi_deriv (diff witness) _).continuousAt.comp g))

theorem gradient_zero : gradient 0 = 3 := by
  simp [gradient,Pb',Profile.psi_center]

theorem above {z : ℝ} (hz : 0 < z) (hu : 4*z ≤ ub) : z < curve z := by
  have hh := (valid (4*z) ⟨by positivity,hu⟩).2.1
  exact lt_mul_of_one_lt_right hz hh

theorem decreases {z E P : ℝ} (hz : 0 < z) (hf : 0 < Pressure.f z)
    (hu : 4*z ≤ ub) (he : P ≤ E) (hp : curve z < P) :
    change z E P < 2*(P-curve z) := by
  obtain ⟨_,hψ,hD,hJ⟩ := valid (4*z) ⟨by positivity,hu⟩
  exact sub_neg.mp (excess_negative hz hf hψ hD hJ he hp).1

theorem initial {z E P : ℝ} (hz : 0 < z) (hf : 0 < Pressure.f z)
    (hu : 4*z ≤ ub) (he : P ≤ E) (hp : curve z < P) (hg : 2 < gradient z) :
    change z E P < 0 := by
  obtain ⟨_,hψ,hD,hJ⟩ := valid (4*z) ⟨by positivity,hu⟩
  have h₀ : 0 < Pb z (psi (4*z)) := hz.trans (above hz hu)
  have h₁ := h₀.trans hp
  have h₂ : 0 < Pressure.slope z (Pb z (psi (4*z))) := by unfold Pressure.slope; positivity
  have h₃ : 0 < Pressure.slope z P := by unfold Pressure.slope; positivity
  have h₄ : 0 < 2*P/Pressure.f z := by positivity
  unfold gradient at hg
  have h := excess_identity z E P (psi (4*z)) (psiOf (diff witness) (4*z))
  rw [excessRate] at h
  have hx := (barrier_signs hz hf hψ hD hJ).1
  have ha := mul_nonneg (sub_nonneg.mpr he) (add_nonneg h₃.le
    (show 0 ≤ Pb' z (psi (4*z)) (psiOf (diff witness) (4*z)) by linarith only [hg]))
  have hb := mul_pos (sub_pos.mpr hp) (show 0 <
    Pb' z (psi (4*z)) (psiOf (diff witness) (4*z)) + 2*Pressure.slope z (Pb z (psi (4*z))) +
    2*P/Pressure.f z - 2 by linarith only [hg,h₂,h₄])
  unfold curve at hb
  unfold change gradient
  linarith only [h,hx,ha,hb]

/-- Comparison on a closed annulus with right derivatives only. -/
theorem no_rise {a b : ℝ} {e d : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn e (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt e (d x) (Ici x) x)
    (hr : ∀ x ∈ Ico a b, 0 < e x → d x < 0) (ha : e a ≤ 0) : e b ≤ 0 := by
  by_contra! h
  have cnt (x : ℝ) (hx : x ∈ Ico a b) (hx' : e x = e b / 2) : d x < 0 :=
    hr x hx (by linarith)
  have hh := image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => e b/2)
    (B' := fun _ => 0) hc hd (by linarith) (fun x => hasDerivAt_const x (e b/2))
    cnt (right_mem_Icc.mpr hab)
  linarith

variable (s : Star)
def z := s.f.d.z ∘ s.u
def pressure := s.f.d.P ∘ s.u
def rate (x : ℝ) := s.f.d.h (s.u x)/s.path.A x
def e (x : ℝ) := pressure s x-curve (z s x)
def d (x : ℝ) := change (z s x) (s.E (s.u x)) (pressure s x)*rate s x

variable {s} (h : s.Regular) {x : ℝ}
include h

theorem speed (hx : x ≤ s.stop) : 0 < rate s x ∧ rate s x ≤ 1 := by
  have ha := zero_lt_one.trans (h.low hx)
  exact ⟨div_pos (h.hpos hx) ha,div_le_one_of_le₀ (le_add_of_nonneg_right (h.tpos hx).le) ha.le⟩

theorem cont : ContinuousOn (e s) (Iic s.stop) :=
  h.cP.sub ((show Continuous curve from continuous_iff_continuousAt.mpr fun w =>
    (derivative w).continuousAt).comp_continuousOn h.cz)

theorem center : Tendsto (e s) atBot (𝓝 0) := by
  have he := h.centerP.sub ((derivative 0).continuousAt.tendsto.comp h.centerZ)
  rw [show 0-curve 0 = 0 by simp [curve,Pb]] at he
  exact he

theorem deriv (hx : x < s.stop) : HasDerivWithinAt (e s) (d s x) (Ici x) x := by
  have ph := (h.phase x hx).dipole
  have hz := ph.Dz.comp x (h.clock x hx) (h.maps x)
  have hp := ph.DP.comp x (h.clock x hx) (h.maps x)
  apply (hp.sub ((derivative _).comp_hasDerivWithinAt x hz)).congr_deriv
  have heq : s.f.d.g (s.u x) = Pressure.slope (z s x) (pressure s x) := by
    rw [Reduction.Fields.g,h.hsquare hx.le]
    rfl
  rw [heq]
  simp only [d,change,rate,pressure,z,path,Function.comp_apply]
  ring

theorem near (hd : s.Dominant) : ∀ᶠ x in atBot, e s x ≤ 0 := by
  have hg := gradient_cont.tendsto.comp h.centerZ
  rw [gradient_zero] at hg
  have hu := h.centerZ.const_mul 4
  rw [mul_zero] at hu
  obtain ⟨a,ha⟩ := eventually_atBot.mp (((eventually_lt_atBot s.stop).and
    (hg.eventually_const_lt (by norm_num : (2:ℝ) < 3))).and
      (hu.eventually_lt_const (show 0 < ub by norm_num [ub])))
  filter_upwards [eventually_le_atBot a] with y hy
  by_contra! hp
  obtain ⟨b,hb,hb'⟩ := ((eventually_lt_atBot y).and
    ((center h).eventually_lt_const (show 0 < e s y / 2 by positivity))).exists
  have sub : Icc b y ⊆ Iic s.stop := fun _ hz => hz.2.trans (ha y hy).1.1.le
  have cmp (t : ℝ) (ht : t ∈ Ico b y) (he : e s t = e s y/2) : d s t < 0 := by
    obtain ⟨⟨hs,hg'⟩,hu'⟩ := ha t (ht.2.le.trans hy)
    have hpt : curve (z s t) < pressure s t := sub_pos.mp (show 0 < e s t from (half_pos hp).trans_eq he.symm)
    exact mul_neg_of_neg_of_pos (initial (h.compact t hs.le).1 (h.compact t hs.le).2
      hu'.le (hd t hs) hpt hg') (speed h hs.le).1
  have hh := image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => e s y/2)
    (B' := fun _ => 0) ((cont h).mono sub)
    (fun t ht => deriv h (ha t (ht.2.le.trans hy)).1.1) hb'.le
    (fun t => hasDerivAt_const t (e s y/2)) cmp (right_mem_Icc.mpr hb.le)
  linarith

end Barrier
end KerrGaps.Hartle.Star
