import KerrGaps.HartlePair
import KerrGaps.UniformReadout

/-!
# Sharpness for the ordered class, given a regular uniform family

The comparison gives strict inequalities for every member of the
class. The reverse bound uses only existence of regular uniform
spheres approaching compactness 4/9, with axial solutions for the
magnetic entries. No limiting perturbation data are assumed.
-/

noncomputable section
namespace KerrGaps.Hartle

open Set Filter Rigidity
open scoped Topology

def orderedValues (g : Star → ℝ) : Set ℝ :=
  {v | ∃ s : Star, s.Regular ∧ s.Ordered ∧ g s = v}

def magneticValues (σ : ℝ) : Set ℝ :=
  {v | ∃ (s : Star) (d : Mode), s.Regular ∧ s.Ordered ∧ d.Regular s σ ∧
    σ * d.observed s σ = v}

private theorem lower_limit {f : ℕ → ℝ} {a : ℝ} {U : Set ℝ} (lower : ∀ v ∈ U, a < v)
    (mem : ∀ᶠ n in atTop, f n ∈ U) (lim : Tendsto f atTop (𝓝 a)) : IsGLB U a :=
  ⟨fun _ h => (lower _ h).le,fun _ h => ge_of_tendsto lim (mem.mono fun _ hv => h hv)⟩

namespace Saturation.Sequence

variable {s : ℕ → Star} (f : Sequence s)
include f

private theorem greatest {g : Star → ℝ} {L : ℝ}
    (lt : ∀ a : Star, a.Regular → a.Ordered → L < g a)
    (lim : Tendsto (fun n => g (s n)) atTop (𝓝 L)) :
    IsGLB (orderedValues g) L := by
  refine lower_limit ?_ (f.ordered.mono fun n h => ⟨s n,h.1,h.2,rfl⟩) lim
  rintro _ ⟨a,h,m,rfl⟩
  exact lt a h m

/-- A single regular uniform family approaches all four infima. -/
theorem infima :
    IsGLB (orderedValues fun a => a.surface.Qbar-1) (Uniform.endpoint.Qbar-1) ∧
    IsGLB (orderedValues fun a => a.surface.Ibar-4) (Uniform.endpoint.Ibar-4) ∧
    IsGLB (orderedValues fun a => a.surface.Lambda) Uniform.endpoint.Lambda ∧
    IsGLB (orderedValues fun a => a.surface.Lambda/a.surface.Ibar^2)
      (Uniform.endpoint.Lambda/Uniform.endpoint.Ibar^2) := by
  have hq := f.quadrupole
  obtain ⟨hi,hl⟩ := i_love f.ordered hq
  have hp : 0 < Uniform.endpoint.Ibar := by linarith only [Uniform.Digits.inertia.1]
  exact ⟨f.greatest (fun _ h m => sub_lt_sub_right (h.ordered m).2 _) (hq.sub_const 1),
    f.greatest (fun _ h m => sub_lt_sub_right (h.inertia m) _) (hi.sub_const 4),
    f.greatest (fun _ h m => h.electric m) hl,
    f.greatest (fun _ h m => (h.ordered m).1) (hl.div (hi.pow 2) (pow_pos hp 2).ne')⟩

/-- The same assertion for the two signed magnetic responses. -/
theorem magnetic_infima {d e : ℕ → Mode}
    (hp : ∀ᶠ n in atTop, (d n).Regular (s n) 1)
    (hm : ∀ᶠ n in atTop, (e n).Regular (s n) (-1)) :
    IsGLB (magneticValues 1) Orbit.staticValue ∧
    IsGLB (magneticValues (-1)) (-Orbit.irrotationalValue) := by
  obtain ⟨_,_,hd,he⟩ := responses f.ordered f.quadrupole hp hm
  constructor
  · refine lower_limit ?_ ((f.ordered.and hp).mono fun n h =>
      ⟨s n,d n,h.1.1,h.1.2,h.2,one_mul _⟩) hd
    rintro _ ⟨a,b,h,m,w,rfl⟩
    rw [one_mul]
    exact h.static_bound m w
  refine lower_limit ?_ ((f.ordered.and hm).mono fun n h =>
    ⟨s n,e n,h.1.1,h.1.2,h.2,neg_one_mul _⟩) he.neg
  rintro _ ⟨a,b,h,m,w,rfl⟩
  rw [neg_one_mul]
  exact h.irrotational_bound m w

end Saturation.Sequence
end KerrGaps.Hartle
