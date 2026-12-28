import KerrGaps.RigidityMagneticFlow
import KerrGaps.RigidityMagneticExterior
import KerrGaps.RigidityMagneticSensitivity

/-!
# Static and irrotational quadrupoles for endpoint rigidity

The rate hypotheses in Bridge.responses follow for the actual local
readouts from the two projected equations. The crossing hypotheses use
the same readouts and the same equations on the limiting orbit.
-/

noncomputable section
namespace KerrGaps.Rigidity.Bridge

open Set Filter Sharp
open Magnetic (Motion State basis read)

def magneticConstant (l a : ℝ) : ℝ := 648*(1+(|l|+|a|))^2

theorem magneticConstant_pos (l a : ℝ) : 0 < magneticConstant l a := by
  unfold magneticConstant
  positivity

variable {c : Reference} {σ l a D : ℝ}

section Single

variable {p : Region.Path} {q b : ℝ → ℝ} {r : ℝ}

theorem Data.magnetic_bound (f : Data c p q r) (hs : State σ)
    (h : Motion σ p.A p.t b r) (hD : magneticConstant l a ≤ D) :
    (segment p q r).LocalRate (Magnetic.observed σ p b) l a D 5 where
  cont := (h.observed_cont hs f).mono Icc_subset_Iic_self
  rate x hx hx' := by
    have hz : x ∈ Icc 0 r := Ico_subset_Icc_self hx
    have ha := f.flow.low x hz.2
    have hb := (h.pos hs f hz.2).le
    have zone : Magnetic.Zone (p.A x) := ⟨ha,f.low _ hz,f.small _ hz⟩
    have cap := f.cap x hz
    refine ⟨_, Magnetic.observed_deriv hs ha hb (f.flow.da x hx.2) (h.deriv x hx.2),
      (zone.speed_bound hs (f.flow.post x hz.2).le cap hb).trans
        (mul_le_mul_of_nonneg_right (le_trans ?_ hD) (sub_nonneg.mpr cap))⟩
    have hv : |read σ (p.A x) (b x)| ≤ |l|+|a| := by
      change |Magnetic.observed σ p b x| ≤ _
      linarith only [abs_sub_abs_le_abs_sub (Magnetic.observed σ p b x) l,hx',le_abs_self a]
    unfold magneticConstant
    gcongr

theorem Data.magnetic_local (f : Data c p q r) (hs : State σ)
    (h : Motion σ p.A p.t b r) (l a : ℝ) :
    (segment p q r).LocalRate (Magnetic.observed σ p b) l a (magneticConstant l a) 5 :=
  f.magnetic_bound hs h le_rfl

end Single

section Sequence

variable {p : ℕ → Region.Path} {q b : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
  {R B : ℝ → ℝ}

theorem magnetic_crossing (hs : State σ) (hR : 1 < R 0)
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (h : ∀ᶠ n in atTop, Motion σ (p n).A (p n).t (b n) (r n))
    (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (href : Motion σ R (fun z => control (R z)) B 0)
    (hvalue : read σ (R 0) (B 0) = l) :
    Crossing (Law.axial σ (5+σ)) (fun n => (p n).A)
      (fun n => (segment (p n) (q n) (r n)).t)
      R (fun n => Magnetic.observed σ (p n) (b n)) l (basis hs hR).value := by
  have ht (z : ℝ) (hz : z ≤ 0) : control (R z) ∈ Icc 0 (R z) :=
    control_bounds (hrange z hz).1
  refine ⟨5,1/4,b,B,by norm_num,?_,href.solution hs hrange ht le_rfl,
    fun z hz => (href.range hs hrange ht hz).1,?_, (Magnetic.basis_value hs hR _).trans hvalue⟩
  · filter_upwards [f,h] with n hn hb
    obtain ⟨ha,ht'⟩ := Magnetic.geometry hn
    exact hb.solution hs ha ht' hn.time
  · filter_upwards [hcross] with n hn
    rw [Magnetic.basis_value,Magnetic.observed,hn]

theorem magnetic_local (hs : State σ)
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (h : ∀ᶠ n in atTop, Motion σ (p n).A (p n).t (b n) (r n))
    (hD : magneticConstant l a ≤ D) :
    ∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate
      (Magnetic.observed σ (p n) (b n)) l a D 5 :=
  (f.and h).mono (fun _ hn => hn.1.magnetic_bound hs hn.2 hD)

/-- Both hypotheses dP and dM with a common constant, retaining the
sign of the coefficient of the irrotational response. -/
theorem magnetic_pair {bp bm : ℕ → ℝ → ℝ} {p₀ m₀ : ℝ}
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hp : ∀ᶠ n in atTop, Motion 1 (p n).A (p n).t (bp n) (r n))
    (hm : ∀ᶠ n in atTop, Motion (-1) (p n).A (p n).t (bm n) (r n))
    (hD : max (magneticConstant p₀ a) (magneticConstant m₀ a) ≤ D) :
    (∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate
      (Magnetic.observed 1 (p n) (bp n)) p₀ a D 5) ∧
    (∀ᶠ n in atTop, (segment (p n) (q n) (r n)).LocalRate
      (Magnetic.observed (-1) (p n) (bm n)) m₀ a D 5) :=
  ⟨magnetic_local (Or.inl rfl) f hp (max_le_iff.mp hD).1,
   magnetic_local (Or.inr rfl) f hm (max_le_iff.mp hD).2⟩

/-- The two crossing terms in Readouts, with n reduced to 6 and 4. -/
theorem magnetic_crossings {bp bm : ℕ → ℝ → ℝ} {Bp Bm : ℝ → ℝ} {p₀ m₀ : ℝ}
    (hR : 1 < R 0)
    (f : ∀ᶠ n in atTop, Data c (p n) (q n) (r n))
    (hcross : ∀ᶠ n in atTop, (p n).A 0 = R 0)
    (hp : ∀ᶠ n in atTop, Motion 1 (p n).A (p n).t (bp n) (r n))
    (hm : ∀ᶠ n in atTop, Motion (-1) (p n).A (p n).t (bm n) (r n))
    (hrange : ∀ z ≤ 0, R z ∈ Icc (1 : ℝ) 3)
    (hrefp : Motion 1 R (fun z => control (R z)) Bp 0)
    (hrefm : Motion (-1) R (fun z => control (R z)) Bm 0)
    (hvp : read 1 (R 0) (Bp 0) = p₀)
    (hvm : read (-1) (R 0) (Bm 0) = m₀) :
    Crossing (Law.axial 1 6) (fun n => (p n).A) (fun n => (segment (p n) (q n) (r n)).t)
      R (fun n => Magnetic.observed 1 (p n) (bp n)) p₀ (basis (σ := 1) (Or.inl rfl) hR).value ∧
    Crossing (Law.axial (-1) 4) (fun n => (p n).A) (fun n => (segment (p n) (q n) (r n)).t)
      R (fun n => Magnetic.observed (-1) (p n) (bm n)) m₀ (basis (σ := -1) (Or.inr rfl) hR).value := by
  have u := magnetic_crossing (Or.inl rfl) hR f hcross hp hrange hrefp hvp
  have v := magnetic_crossing (Or.inr rfl) hR f hcross hm hrange hrefm hvm
  norm_num at u v
  exact ⟨u,v⟩

end Sequence

end KerrGaps.Rigidity.Bridge
end
