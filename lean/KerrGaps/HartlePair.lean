import KerrGaps.HartleRigidity

/-!
# The I and Love limits do not require magnetic perturbations

The ordinary Hartle data already include the dipole and electric
solutions. In particular no existence hypothesis on either axial
quadrupole is needed to conclude convergence of these two readouts.
-/

noncomputable section
namespace KerrGaps

open Set Filter Sharp Sharp.Exterior
open scoped Topology

namespace Rigidity.Bridge

theorem two_limits {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (fn : ∀ᶠ n in atTop, Normalized (p n) (q n) (r n))
    (hs : Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Qbar)
      atTop (𝓝 Uniform.endpoint.Qbar))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = Orbit.A 0) :
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Ibar) atTop (𝓝 Uniform.endpoint.Ibar) ∧
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Lambda) atTop (𝓝 Uniform.endpoint.Lambda) := by
  have f := eventual_data fn hs
  have tr := fn.mono fun _ h => h.trace
  have ref := Orbit.incoming
  obtain ⟨v,hv,hc⟩ := margin
  obtain ⟨ss,ps⟩ := sequence hv hc f (observed_spin f tr hs) hcross ref.cont ref.range ref.rate
  have hR : 1 < Orbit.A 0 := by rw [Orbit.A_zero]; norm_num
  have g := vacuum_geometry hR
  obtain ⟨β,hβ,hb⟩ := ref.positive_i
  obtain ⟨γ,hγ,hl⟩ := ref.positive_l
  have di : Crossing (Law.axial 1 2) (fun n => (p n).A)
      (fun n => (segment (p n) (q n) (r n)).t) Orbit.A
      (fun n => (segment (p n) (q n) (r n)).i) Uniform.endpoint.Ibar
      (fun z => Matching.dipoleInertia (Orbit.A 0) z (H (Orbit.A 0))) := by
    refine ⟨2,β,(fun n => b (p n)),_,hβ,f.mono (fun _ hn => hn.past.dipole),
      ref.dipole,hb,?_,Orbit.inertia_join⟩
    filter_upwards [hcross] with n hn
    change Matching.dipoleInertia (Orbit.A 0) (b (p n) 0) (H (Orbit.A 0)) = inertia (p n) 0
    rw [inertia,hn]
  have dl := electric_crossing f hcross g ref.electric hγ hl
    (l := Uniform.endpoint.Lambda) Orbit.electric_join
  have hi := di.tendsto ps ss.crossing hR (fun _ _ _ =>
    ⟨2/3,by norm_num,Law.axial_regular (by norm_num) 1⟩) (inertia_continuous g)
  have he := dl.tendsto ps ss.crossing hR (fun d _ hd =>
    ⟨4*d^2/3,by positivity,Law.electric_regular hd⟩) (tide_continuous g)
  have hq : Minimizing _ _ _ _ := ⟨by linarith only [Uniform.inertia.1],ss.estimates,ss.spin,hi⟩
  have hL := hq.response (by norm_num : (0:ℝ) < 1)
    (electricConstant_pos _ _).le le_rfl he (electric_local f le_rfl)
  exact ⟨hq.inertia.congr' ((f.and tr).mono fun _ hn => (hn.1.surface hn.2).2),
    hL.congr' (fn.mono fun _ h => h.tide)⟩

end Rigidity.Bridge

open Rigidity

/-- Spin rigidity for inertia and electric tides on the same stars.
Only the regular background, Hartle data and density ordering enter. -/
theorem Hartle.i_love {s : ℕ → Hartle.Star}
    (f : ∀ᶠ n in atTop, (s n).Regular ∧ (s n).Ordered)
    (hs : Tendsto (fun n => (s n).surface.Qbar) atTop (𝓝 Uniform.endpoint.Qbar)) :
    Tendsto (fun n => (s n).surface.Ibar) atTop (𝓝 Uniform.endpoint.Ibar) ∧
    Tendsto (fun n => (s n).surface.Lambda) atTop (𝓝 Uniform.endpoint.Lambda) := by
  have lim := Hartle.spin_limit f hs
  have m := f.mono fun _ h => h.1.model h.2
  obtain ⟨z,hz⟩ := cuts (p := fun n => (s n).path) (q := fun n => (s n).spin)
    (r := fun n => (s n).stop) m lim
  obtain ⟨hi,hl⟩ := Bridge.two_limits (p := fun n => shiftPath (z n) (s n).path)
    (q := fun n => shift (z n) (s n).spin) (r := fun n => (s n).stop-z n)
    ((m.and hz).mono fun _ h => Shift.normalized h.1 h.2)
    (by simpa only [Shift.surface,Hartle.Star.obs] using lim) (hz.mono fun _ h => Shift.center h)
  simp only [Shift.surface] at hi hl
  exact ⟨hi.congr' (f.mono fun _ h => congrArg Matching.Surface.Ibar h.1.surface_eq),
    hl.congr' (f.mono fun _ h => congrArg Matching.Surface.Lambda h.1.surface_eq)⟩

end KerrGaps
