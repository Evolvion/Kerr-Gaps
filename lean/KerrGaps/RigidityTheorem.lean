import KerrGaps.RigidityTranslate

/-!
# Rigidity at the sharp spin bound for the projected stellar equations

Each trajectory can have its own origin of time and matching radius.
Neither a crossing nor a reference trajectory is input. The magnetic
solutions are needed only for the corresponding observable limits.
The mass theorem is independent of the magnetic equations.
-/

noncomputable section
namespace KerrGaps.Rigidity

open Set Filter Sharp Sharp.Exterior
open scoped Topology

/-- In mass units u = radius/M. The total profile is extended by 0 to
negative radii and by 1 through the exterior. Only monotonicity and
range are used outside the physical segment. -/
structure Mass (p : Region.Path) (r : ℝ) (u m : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Iic r)
  pos : ∀ x ≤ r, 0 < u x
  rate : ∀ x < r, HasDerivWithinAt u (u x * (p.A x - p.t x) / p.A x) (Ici x) x
  endpt : u r * C (p.A r) = 1
  mono : Monotone m
  range : ∀ x, m x ∈ Icc (0:ℝ) 1
  enclosed : ∀ x ≤ r, m (u x) = fraction (u x) (p.A x - p.t x)

variable {p : ℕ → Region.Path} {q bp bm u m : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
  (f : ∀ᶠ n in atTop, Model (p n) (q n) (r n))
  (hs : Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Qbar)
      atTop (𝓝 Uniform.endpoint.Qbar))
include f hs

/-- The measured spin limit forces the inertia, electric deformability
and signed static and irrotational magnetic quadrupoles to approach the
values computed from the limiting uniform sphere. -/
theorem observables
    (hp : ∀ᶠ n in atTop, Magnetic.Motion 1 (p n).A (p n).t (bp n) (r n))
    (hm : ∀ᶠ n in atTop, Magnetic.Motion (-1) (p n).A (p n).t (bm n) (r n)) :
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Ibar) atTop (𝓝 Uniform.endpoint.Ibar) ∧
    Tendsto (fun n => (Stellar.surface (p n) (q n) (r n)).Lambda) atTop (𝓝 Uniform.endpoint.Lambda) ∧
    Tendsto (fun n => Magnetic.observed 1 (p n) (bp n) (r n)) atTop (𝓝 Orbit.staticValue) ∧
    Tendsto (fun n => Magnetic.observed (-1) (p n) (bm n) (r n)) atTop (𝓝 Orbit.irrotationalValue) := by
  obtain ⟨z,hz⟩ := cuts f hs
  have g : ∀ᶠ n in atTop, Bridge.Normalized (shiftPath (z n) (p n)) (shift (z n) (q n))
      (r n-z n) := (f.and hz).mono fun _ h => Shift.normalized h.1 h.2
  have hi : 0 < Bridge.inertiaAt Orbit.A Orbit.dip := by
    rw [Orbit.inertia_join]
    linarith only [Uniform.inertia.1]
  have h := Bridge.four_limits (bp := fun n => shift (z n) (bp n))
    (bm := fun n => shift (z n) (bm n)) g (by simpa only [Shift.surface] using hs)
    (hz.mono fun _ h => Shift.center h)
    (hp.mono fun _ h => Shift.magnetic _ h) (hm.mono fun _ h => Shift.magnetic _ h)
    Orbit.incoming hi
  simpa only [Shift.surface,Shift.observed,Orbit.inertia_join,Orbit.electric_join,
    Orbit.axial,Orbit.A_zero,Orbit.w_zero,Orbit.staticValue,Orbit.irrotationalValue] using h

/-- The mass profile converges uniformly on the entire real radius axis.
In particular no uniform upper bound for the surface radii is assumed. -/
theorem enclosed_mass (h : ∀ᶠ n in atTop, Mass (p n) (r n) (u n) (m n)) :
    TendstoUniformly m sphere atTop := by
  obtain ⟨z,hz⟩ := cuts f hs
  have g : ∀ᶠ n in atTop, Bridge.Normalized (shiftPath (z n) (p n)) (shift (z n) (q n))
      (r n-z n) := (f.and hz).mono fun _ hn => Shift.normalized hn.1 hn.2
  have sn : Tendsto (fun n => (Stellar.surface (shiftPath (z n) (p n)) (shift (z n) (q n))
      (r n-z n)).Qbar) atTop (𝓝 Uniform.endpoint.Qbar) := by
    simpa only [Shift.surface] using hs
  have ref := Orbit.incoming
  refine Bridge.profile (y := fun n => shift (z n) (u n)) (Bridge.eventual_data g sn)
    (g.mono fun _ hn => hn.trace) sn (hz.mono fun _ hn => Shift.center hn) ref.cont ref.range
    ref.rate Orbit.arc Orbit.normalization ?_ ?_ (h.mono fun _ hn => hn.mono)
      (h.mono fun _ hn => hn.range) ?_
  · filter_upwards [h,hz] with n hn hc
    have hu := sub_nonneg.mpr hc.time
    exact ⟨(Shift.cont hn.cont _).mono (Iic_subset_Iic.mpr hu),
      fun _ hx => hn.pos _ (le_sub_iff_add_le.mp (hx.trans hu)),
      fun _ hx => Shift.translated (hn.rate _ (lt_sub_iff_add_lt.mp (hx.trans_le hu)))⟩
  · filter_upwards [h] with n hn
    refine ⟨(Shift.cont hn.cont _).mono Icc_subset_Iic_self,
      fun _ hx => hn.pos _ (le_sub_iff_add_le.mp hx.2),
      fun _ hx => Shift.translated (hn.rate _ (lt_sub_iff_add_lt.mp hx.2)),?_⟩
    simp only [shiftPath,shift,sub_add_cancel,hn.endpt]
  · intro x hx
    filter_upwards [h,hz] with n hn hc
    exact hn.enclosed _ (le_sub_iff_add_le.mp (hx.trans (sub_nonneg.mpr hc.time)))

end KerrGaps.Rigidity
