import KerrGaps.UniformTracking

/-!
# Uniform estimate for the difference of the two forced rates

Rewriting the source in terms of Y removes division by t. We use only
elementary estimates on sums and products. The constants here serve
to prove convergence, not to estimate an astrophysical error bar.
-/

noncomputable section
namespace KerrGaps.Hartle.Saturation

structure Close (r a b K : ℝ) : Prop where
  left : |a| ≤ K
  right : |b| ≤ K
  error : |a-b| ≤ K*r

namespace Close

variable {r a b u v K L : ℝ}

theorem nonneg (h : Close r a b K) : 0 ≤ K := (abs_nonneg _).trans h.left

theorem scalar (hr : 0 ≤ r) (a : ℝ) : Close r a a |a| :=
  ⟨le_rfl,le_rfl,by rw [sub_self,abs_zero];exact mul_nonneg (abs_nonneg _) hr⟩

theorem add (h : Close r a b K) (g : Close r u v L) :
    Close r (a+u) (b+v) (K+L) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [show a+u-(b+v) = a-b+(u-v) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.error g.error)

theorem sub (h : Close r a b K) (g : Close r u v L) :
    Close r (a-u) (b-v) (K+L) := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.left g.left),
    (abs_sub _ _).trans (add_le_add h.right g.right),?_⟩
  rw [show a-u-(b-v) = a-b-(u-v) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add h.error g.error)

theorem mul (h : Close r a b K) (g : Close r u v L) :
    Close r (a*u) (b*v) (2*K*L) := by
  have hm : K*L ≤ 2*K*L := by linarith only [mul_nonneg h.nonneg g.nonneg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) h.nonneg).trans hm
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) h.nonneg).trans hm
  rw [show a*u-b*v = a*(u-v)+v*(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show 2*K*L*r=K*(L*r)+L*(K*r) by ring]
  exact add_le_add (mul_le_mul h.left g.error (abs_nonneg _) h.nonneg)
    (mul_le_mul g.right h.error (abs_nonneg _) g.nonneg)

theorem sq (h : Close r a b K) : Close r (a^2) (b^2) (2*K*K) := by
  rw [pow_two,pow_two]
  exact h.mul h

theorem div (h : Close r a b K) (hr : 0 ≤ r) (d : ℝ) :
    Close r (a/d) (b/d) (2*K*|d⁻¹|) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (scalar hr _)

end Close

def force (A t b Y q : ℝ) :=
  (2*A-4*t-2*b-Y)*q +
    A*((2*A+b)^2 - 4*(A-t)^2 - 4)/6 + 4*t/3 +
    Y*t^2*((2*A+b)^2 - 4*(A-t)^2 + 2)/12 +
    Y*(4+8*A^2+4*A*b-b^2)/24

theorem force_eq (A t b T q : ℝ) (ht : 0 < t) :
    force A t b (T/t^2) q =
      (2*A-4*t-2*b-T/t^2)*q+Spin.source A t b T := by
  unfold force Spin.source
  field_simp
  ring

theorem force_close {A t b y a u v z r q : ℝ} (hr : 0 ≤ r)
    (ha : Close r A a 3) (ht : Close r t u 3)
    (hb : Close r b v 150) (hy : Close r y z 650) (hq : Close r q q 14) :
    |force A t b y q - force a u v z q| ≤ 10^12*r := by
  have c := Close.scalar hr
  have d := (((c 2).mul ha).add hb).sq.sub ((c 4).mul (ha.sub ht).sq)
  have f := (((((c 2).mul ha).sub ((c 4).mul ht)).sub ((c 2).mul hb)).sub hy).mul hq
  have g := f.add ((ha.mul (d.sub (c 4))).div hr 6)
  have h := g.add (((c 4).mul ht).div hr 3)
  have i := h.add (((hy.mul ht.sq).mul (d.add (c 2))).div hr 12)
  have j := (((c 4).add ((c 8).mul ha.sq)).add (((c 4).mul ha).mul hb)).sub hb.sq
  exact (i.add ((hy.mul j).div hr 24)).error.trans (mul_le_mul_of_nonneg_right (by norm_num) hr)

end KerrGaps.Hartle.Saturation
