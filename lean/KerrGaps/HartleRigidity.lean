import KerrGaps.HartleBounds

/-!
# Rigidity of the physical mass profile

Radius and enclosed mass are expressed in units of the total mass.
The supremum definition gives a profile on every real radius, including
the vacuum, even when the radii of the sequence have no uniform bound.
Monotonicity and the value of the profile at each fluid point are
consequences of the radial equations.
-/

noncomputable section
namespace KerrGaps.Hartle

open Set Filter Sharp
open scoped Topology

namespace Star

variable (s : Star)

def total := s.f.r (s.u s.stop)*s.f.d.z (s.u s.stop)
def radius (x : ℝ) := s.f.r (s.u x)/s.total
def enclosed (x : ℝ) := s.radius x*s.f.d.z (s.u x)
def samples (y : ℝ) := insert 0 (s.enclosed '' {x | x ≤ s.stop ∧ s.radius x ≤ y})
def mass (y : ℝ) := sSup (s.samples y)

namespace Regular

variable {s : Star} (h : s.Regular) {x : ℝ}
include h

theorem total_pos : 0 < s.total :=
  mul_pos h.boundary.2.2.1 (h.compact _ le_rfl).1

theorem radius_pos (hx : x ≤ s.stop) : 0 < s.radius x :=
  div_pos (h.signs hx).2.2.1 h.total_pos

theorem radius_cont : ContinuousOn s.radius (Iic s.stop) :=
  h.cr.div_const _

theorem radius_rate (hx : x < s.stop) :
    HasDerivWithinAt s.radius (s.radius x*(s.path.A x-s.path.t x)/s.path.A x) (Ici x) x := by
  apply (((h.phase x hx).Dr.comp x (h.clock x hx) (h.maps x)).div_const s.total).congr_deriv
  simp only [radius,path,Function.comp_apply,Reduction.Fields.A]
  ring

theorem radius_strict : StrictMonoOn s.radius (Iic s.stop) := by
  intro x _ y hy hxy
  have hc := h.radius_cont.mono (show Icc x y ⊆ Iic s.stop from fun _ hz => hz.2.trans hy)
  refine sub_pos.mp (Comparison.positive_before (e := fun z => s.radius y - s.radius z)
    (de := fun z => -(s.radius z*(s.path.A z-s.path.t z)/s.path.A z))
    hxy (continuousOn_const.sub hc) (fun z hz => (h.radius_rate (hz.2.trans_le hy)).const_sub _)
    ?_ (sub_nonneg.mpr le_rfl))
  intro z hz _
  have hxz := hz.2.le.trans hy
  have hs : s.path.A z-s.path.t z = s.f.d.h (s.u z) := add_sub_cancel_right _ _
  rw [hs]
  exact neg_neg_of_pos (div_pos (mul_pos (h.radius_pos hxz) (h.hpos hxz))
    (zero_lt_one.trans (h.low hxz)))

theorem mass_rate (hx : x < s.stop) :
    HasDerivWithinAt s.enclosed
      (s.radius x*s.E (s.u x)*s.f.d.h (s.u x)/s.path.A x) (Ici x) x := by
  apply ((h.radius_rate hx).mul
    ((h.phase x hx).dipole.Dz.comp x (h.clock x hx) (h.maps x))).congr_deriv
  simp only [path,Function.comp_apply,Reduction.Fields.A]
  ring

theorem enclosed_mono : MonotoneOn s.enclosed (Iic s.stop) := by
  intro x _ y hy hxy
  have hc : ContinuousOn s.enclosed (Icc x y) :=
    (h.radius_cont.mul h.cz).mono fun _ hz => hz.2.trans hy
  refine Rigidity.ordered hc ?_ (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  intro z hz
  have hz' := hz.2.trans_le hy
  exact ⟨_,h.mass_rate hz',div_nonneg
    (mul_nonneg (mul_nonneg (h.radius_pos hz'.le).le (h.density z hz')) (h.hpos hz'.le).le)
    (zero_lt_one.trans (h.low hz'.le)).le⟩

theorem enclosed_stop : s.enclosed s.stop = 1 := by
  unfold enclosed radius
  rw [div_mul_eq_mul_div]
  exact div_self h.total_pos.ne'

theorem samples_upper (y : ℝ) : ∀ a ∈ s.samples y, a ≤ 1 := by
  rintro a (rfl | ⟨x,⟨hx,_⟩,rfl⟩)
  · exact zero_le_one
  exact (h.enclosed_mono hx (mem_Iic.mpr le_rfl) hx).trans_eq h.enclosed_stop

theorem sampled {y a : ℝ} (ha : a ∈ s.samples y) : a ≤ s.mass y :=
  le_csSup ⟨1,h.samples_upper y⟩ ha

theorem evaluates (hx : x ≤ s.stop) : s.mass (s.radius x) = s.enclosed x := by
  refine le_antisymm (csSup_le ⟨0,Or.inl rfl⟩ ?_)
    (h.sampled (Or.inr ⟨x,⟨hx,le_rfl⟩,rfl⟩))
  rintro a (rfl | ⟨y,⟨hy,hry⟩,rfl⟩)
  · exact (mul_pos (h.radius_pos hx) (h.compact _ hx).1).le
  exact h.enclosed_mono hy hx ((h.radius_strict.le_iff_le hy hx).mp hry)

theorem mass : Rigidity.Mass s.path s.stop s.radius s.mass where
  cont := h.radius_cont
  pos _ hx := h.radius_pos hx
  rate _ hx := h.radius_rate hx
  endpt := by rw [h.compactness]; exact h.enclosed_stop
  mono := by
    intro x y hxy
    refine csSup_le ⟨0,Or.inl rfl⟩ (fun a ha => h.sampled ?_)
    rcases ha with rfl | ⟨z,⟨hz,hr⟩,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨z,⟨hz,hr.trans hxy⟩,rfl⟩
  range y := ⟨h.sampled (Or.inl rfl),csSup_le ⟨0,Or.inl rfl⟩ (h.samples_upper y)⟩
  enclosed x hx := by
    have eq : s.path.A x - s.path.t x = s.f.d.h (s.u x) := add_sub_cancel_right _ _
    rw [h.evaluates hx,Rigidity.fraction,eq,h.hsquare hx,enclosed]
    ring

end Regular
end Star

variable {s : ℕ → Star}
  (f : ∀ᶠ n in atTop, (s n).Regular ∧ (s n).Ordered)
  (hs : Tendsto (fun n => (s n).surface.Qbar) atTop (𝓝 Uniform.endpoint.Qbar))
include f hs

theorem spin_limit :
    Tendsto (fun n => (s n).obs.Qbar) atTop (𝓝 Uniform.endpoint.Qbar) :=
  hs.congr' (f.mono fun _ h => congrArg Matching.Surface.Qbar h.1.surface_eq.symm)

/-- Uniform convergence of the mass in units of M throughout the
star and the exterior, from near equality in the spin bound. -/
theorem rigidity : TendstoUniformly (fun n => (s n).mass) Rigidity.sphere atTop :=
  Rigidity.enclosed_mass (p := fun n => (s n).path) (q := fun n => (s n).spin)
    (r := fun n => (s n).stop) (u := fun n => (s n).radius)
    (f.mono fun _ h => h.1.model h.2) (spin_limit f hs) (f.mono fun _ h => h.1.mass)

end KerrGaps.Hartle
