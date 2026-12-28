import KerrGaps.RigidityBridgeTail
import KerrGaps.RigidityEndpoint

/-!
# Rigidity from the observed spin and the projected equations

The angular-momentum and electric solutions on the incoming half-line
are already components of the projected flow. The exterior trace
identifies the limiting spin with the observable in Matching. The only
tail rate estimates supplied to the response theorem are for the three
tidal quadrupoles, each valid just near its limiting value.
-/

noncomputable section

namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp Sharp.Exterior
open Legendre (vA hA)
open scoped Topology

variable {c : Reference}

/-- The regular incoming rotational slope required by Readouts. -/
theorem History.dipole {p : Region.Path} {q : ℝ → ℝ} (f : History c p q) :
    (Law.axial 1 2).Solution p.A p.t (b p) 2 := by
  refine ⟨cont_b f.flow,?_,?_⟩
  · intro x hx
    have g := restrict f.flow hx
    unfold b
    exact ⟨(sub_pos.mpr g.b_pos).le,by linarith only [g.W_basic,g.low x le_rfl]⟩
  · intro x hx
    rw [Law.axial_eq]
    apply (db f.flow x hx).congr_deriv
    unfold Coupling.bRate s
    ring

/-- The regular incoming electric flux required by Readouts. -/
theorem History.electric {p : Region.Path} {q : ℝ → ℝ} (f : History c p q) :
    Law.electric.Solution p.A p.t p.T 36 := by
  refine ⟨f.flow.cT,?_,?_⟩
  · intro x hx
    have g := restrict f.flow hx
    exact ⟨(g.T_pos x le_rfl).le,by linarith only [g.T_line,g.low x le_rfl]⟩
  · intro x hx
    rw [Law.electric_eq (f.flow.posA x hx.le) (f.flow.post x hx.le)]
    exact f.flow.dT x hx

variable {p : ℕ → Region.Path} {q : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
  {u : ℕ → Matching.Surface} {R Y : ℝ → ℝ}

/-- The reference level is the excess read from the actual uniform
surface, not an independent numerical limit. -/
theorem observed_spin
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (tr : ∀ᶠ n in atTop, Trace (p n) (q n) vA hA (r n) (u n))
    (hs : Tendsto (fun n => (u n).Qbar) atTop (𝓝 (referenceSurface c vA hA).Qbar)) :
    Tendsto (fun n => 1 + matched (p n) (q n) (r n)) atTop (𝓝 (1 + level c)) := by
  rw [show 1 + level c = (referenceSurface c vA hA).Qbar by unfold level delta; ring]
  exact hs.congr' ((f.and tr).mono fun _ hn => (hn.1.surface hn.2).1.symm)

/-- Uniform enclosed-mass convergence using the observed spin. No
normalization of the actual surface radius along the sequence is needed. -/
theorem profile {m y : ℕ → ℝ → ℝ} {a : ℝ}
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (tr : ∀ᶠ n in atTop, Trace (p n) (q n) vA hA (r n) (u n))
    (hs : Tendsto (fun n => (u n).Qbar) atTop (𝓝 (referenceSurface c vA hA).Qbar))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (hr : ContinuousOn R (Iic 0)) (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (hdr : ∀ z < 0, HasDerivWithinAt R (drift (R z)) (Ici z) z)
    (ref : SphereArc R Y a) (hY : Y 0 = 1 / C (R 0))
    (hin : ∀ᶠ n in atTop, Radius (p n).A (fun x => (p n).A x - (p n).t x) (y n))
    (hout : ∀ᶠ n in atTop, ContinuousOn (y n) (Icc 0 (r n)) ∧
      (∀ z ∈ Icc 0 (r n), 0 < y n z) ∧
      (∀ z ∈ Ico 0 (r n), HasDerivWithinAt (y n)
        (y n z * ((p n).A z - (p n).t z) / (p n).A z) (Ici z) z) ∧
      y n (r n) * C ((p n).A (r n)) = 1)
    (hmono : ∀ᶠ n in atTop, Monotone (m n))
    (hbound : ∀ᶠ n in atTop, ∀ z, m n z ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ≤ 0, ∀ᶠ n in atTop,
      m n (y n x) = fraction (y n x) ((p n).A x - (p n).t x)) :
    TendstoUniformly m sphere atTop := by
  obtain ⟨v,hv,hc⟩ := margin
  obtain ⟨h₁,h₂⟩ := sequence hv hc f (observed_spin f tr hs) hcross hr hrange hdr
  obtain ⟨j,hj,hj'⟩ := (f.and hcross).exists
  have hp : 0 < C (R 0) := (vacuum_geometry ((hj.past.flow.low 0 le_rfl).trans_eq hj')).posC
  refine h₁.profile ref hp hY ?_ ?_ h₂ hin hmono hbound hm
  · filter_upwards [f,hout] with n hn ho
    exact hn.geometry ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  · filter_upwards [hcross] with n hn
    change V ((p n).A 0) * ((p n).A 0 - V ((p n).A 0)) = C (R 0)
    rw [hn,mul_comm]
    rfl

/-- The three local tidal estimates imply the observed limits.
The absolute inertia rate removes the need for a separate sharp
inertia comparison or a lower bound for t/V on the tail. -/
theorem responses {v : ℝ} (hv : 0 < v) (hc : ∀ z ∈ domain, v ≤ pair z)
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (tr : ∀ᶠ n in atTop, Trace (p n) (q n) vA hA (r n) (u n))
    (hs : Tendsto (fun n => (u n).Qbar) atTop (𝓝 (referenceSurface c vA hA).Qbar))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (hr : ContinuousOn R (Iic 0)) (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (hdr : ∀ z < 0, HasDerivWithinAt R (drift (R z)) (Ici z) z)
    {L P M : ℕ → ℝ → ℝ} {V₀ H₀ c₀ I l₀ p₀ m₀ a D : ℝ} {plus minus : MagneticBasis}
    (rd : Readouts (fun n => segment (p n) (q n) (r n)) (fun n => (p n).A)
      L P M R V₀ H₀ c₀ I l₀ p₀ m₀ plus minus)
    (hi : 0 < I)
    (ha : 0 < a) (hD : 0 ≤ D)
    (dL : ∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate (L n) l₀ a D 6)
    (dP : ∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate (P n) p₀ a D 5)
    (dM : ∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate (M n) m₀ a D 5) :
    Tendsto (fun n => (u n).Ibar) atTop (𝓝 I) ∧
    Tendsto (fun n => L n (r n)) atTop (𝓝 l₀) ∧
    Tendsto (fun n => P n (r n)) atTop (𝓝 p₀) ∧
    Tendsto (fun n => M n (r n)) atTop (𝓝 m₀) := by
  obtain ⟨h₁,h₂⟩ := sequence hv hc f (observed_spin f tr hs) hcross hr hrange hdr
  obtain ⟨i,l,p',m⟩ := h₁.responses h₂ rd hi ha hD dL dP dM
  exact ⟨i.congr' ((f.and tr).mono fun _ hn => (hn.1.surface hn.2).2),l,p',m⟩

end KerrGaps.Rigidity.Bridge
