import KerrGaps.UniformExterior
import KerrGaps.HartleMagnetic

/-!
# Strict comparison with the joined axial reference

Propagation starts at the regular center by damping. Neither a central
series for the star nor first-order separation is a hypothesis.
-/

noncomputable section
namespace KerrGaps

open Set Filter Sharp Sharp.Exterior Rigidity
open scoped Topology

namespace Uniform.Channel.Exterior

theorem lower {c : Channel} {L : ℝ → ℝ} (r : c.Exterior L)
    {p : Region.Path} {v : ℝ → ℝ} {a v₀ : ℝ}
    (f : Region.Flow p a) (fl : Bounds.Flow c.σ c.n a p.A v p.t)
    (ht : ∀ x < a, p.t x < control (p.A x)) (hA : p.A a ≤ 5/3)
    (hb : Tendsto v atBot (𝓝 v₀)) (hL : Tendsto (fun x => L (p.A x)) atBot (𝓝 v₀))
    (hs : (2*c.σ-1)*1-4*c.σ*0-v₀-v₀ < 0) : 0 < c.σ * (v a-L (p.A a)) := by
  let k := fun x => ((2*c.σ-1)*p.A x-4*c.σ*p.t x-v x-c.joined L (p.A x))/p.A x
  let u := fun x => Axial.contact c.σ c.n (p.A x) (c.joined L (p.A x))
    (c.slope L (p.A x)) (p.t x)/p.A x
  have hc : ContinuousOn (fun x => c.joined L (p.A x)) (Iic a) :=
    fun x hx => (r.derivative (domain f x hx)).continuousAt.comp_continuousWithinAt (f.ca x hx)
  have he : Tendsto (fun x => c.joined L (p.A x)) atBot (𝓝 v₀) :=
    hL.congr' ((f.centerA.eventually_lt_const (by norm_num : (1:ℝ) < 5/3)).mono
      fun x hx => (left c L hx.le).symm)
  have hu (x : ℝ) (hx : x < a) : 0 < u x := by
    have ha := domain f x hx.le
    have hs' := active ha
    have hd := ht x hx
    apply div_pos _ (f.posA x hx.le)
    refine lt_of_lt_of_le ?_ (Axial.contact_lower_bound c.sq (r.positive ha) hs'.1 hs'.2
      (contact_zero hs'.2) (fl.post x hx.le) (Or.inr ⟨(r.sign ha).le,hd.le⟩))
    exact mul_pos (div_pos (mul_pos (by norm_num) (r.positive ha)) hs'.1)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne))
  rw [← left c L hA]
  apply Comparison.from_center (k := k) (r := u) ((fl.contb.sub hc).const_mul c.σ)
  · exact ((((f.ca.const_mul (2*c.σ-1)).sub (f.ct.const_mul (4*c.σ))).sub
      fl.contb).sub hc).div f.ca (fun x hx => (f.posA x hx).ne')
  · exact fun x hx => Bounds.derivative fl hx (r.derivative (domain f x hx.le))
  · simpa only [Pi.sub_apply,sub_self,mul_zero] using ((hb.sub he).const_mul c.σ)
  · have hm := (((f.centerA.const_mul (2*c.σ-1)).sub
      (f.centert.const_mul (4*c.σ))).sub hb).sub he
    exact ((hm.eventually_lt_const hs).and (eventually_lt_atBot a)).mono fun x hx =>
      ⟨div_nonpos_of_nonpos_of_nonneg hx.1.le (f.posA x hx.2.le).le,hu x hx.2⟩
  exact fun _ hx => (hu _ hx).le

end Uniform.Channel.Exterior

namespace Hartle.Star.Regular

variable {s : Star} (h : s.Regular)
include h

theorem control_lt (m : s.Ordered) (x : ℝ) (hx : x < s.stop) :
    s.path.t x < control (s.path.A x) :=
  lt_min (h.cap hx) (RatioBridge.strict_cap h.flow (h.mean m) _ hx.le)

theorem boundary_A (m : s.Ordered) : s.path.A s.stop ≤ 5/3 := by
  apply (Rigidity.Bridge.vacuum_geometry (h.low le_rfl)).surface
  rw [← h.endpt]
  exact (RatioBridge.strict_cap h.flow (h.mean m) _ le_rfl).le

end Hartle.Star.Regular
end KerrGaps
