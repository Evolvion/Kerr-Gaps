import KerrGaps.RigiditySelection
import KerrGaps.RatioKernel
import KerrGaps.Vacuum

/-!
# Class B endpoint rigidity of the four observed responses

A fixed crossing is used for all of the readouts. Its geometry is
described by the vacuum variables A, V, H and c, even if the crossing
is still in the fluid. The matching formulas operate on the slopes
selected from the infinite past. The resulting limits are propagated
to the true exterior using only the local rate estimates.
-/

noncomputable section

namespace KerrGaps.Rigidity

open Set Filter
open scoped Topology

/-- An incoming response and its reference satisfy the same projected
law on their respective geometries. Both are bounded by M and the
reference stays above a positive β at this fixed crossing and earlier.
The observed variable is obtained by the same vacuum readout from the
actual and reference solutions. No convergence assumption is included. -/
def Crossing (P : Law) (A t : ℕ → ℝ → ℝ) (R : ℝ → ℝ)
    (f : ℕ → ℝ → ℝ) (target : ℝ) (readout : ℝ → ℝ) : Prop :=
  ∃ (M β : ℝ) (b : ℕ → ℝ → ℝ) (B : ℝ → ℝ), 0 < β ∧
    (∀ᶠ n in atTop, P.Solution (A n) (t n) (b n) M) ∧
    P.Solution R (fun x => control (R x)) B M ∧ (∀ x ≤ 0, β ≤ B x) ∧
    (∀ᶠ n in atTop, readout (b n 0) = f n 0) ∧ readout (B 0) = target

theorem Crossing.tendsto {A t e h f : ℕ → ℝ → ℝ} {R readout : ℝ → ℝ}
    {K target : ℝ} {P : Law} (c : Crossing P A t R f target readout)
    (p : ∀ᶠ n in atTop, Passage (A n) (t n) (e n) (h n) R K)
    (he : Tendsto (fun n => e n 0) atTop (𝓝 0)) (hr : 1 < R 0)
    (hlaw : ∀ d M : ℝ, 0 < d → ∃ k > 0, P.Regular d M k)
    (hc : ∀ b : ℝ, 0 < b → ContinuousAt readout b) :
    Tendsto (fun n => f n 0) atTop (𝓝 target) := by
  obtain ⟨M,β,b,B,hβ,hb,href,hB,hrd,hstar⟩ := c
  have hd : 0 < (R 0-1)/2 := by linarith
  obtain ⟨k,hk,hreg⟩ := hlaw _ M hd
  have ht := Law.selection p he hreg hd (by linarith) hk hb href hβ hB
  have hlim := (hc _ (hβ.trans_le (hB 0 le_rfl))).tendsto.comp ht
  rw [← hstar]
  exact hlim.congr' hrd

theorem inertia_continuous {A V H c : ℝ} (g : Ratio.Geometry A V H c)
    (b : ℝ) (hb : 0 < b) :
    ContinuousAt (fun z => Matching.dipoleInertia A z H) b := by
  have hh : 0 < (1-H^2)/2 := g.idC ▸ g.posC
  have ht : 0 < b + 2*A - H := by linarith only [hb,g.low,g.ltH]
  unfold Matching.dipoleInertia
  exact ((continuousAt_id.add continuousAt_const).sub continuousAt_const).div
    (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sub continuousAt_const))
    (mul_pos (mul_pos (by norm_num) (pow_pos hh 3)) ht).ne'

theorem tide_continuous {A V H c : ℝ} (g : Ratio.Geometry A V H c)
    (T : ℝ) (hT : 0 < T) :
    ContinuousAt (Ratio.tide A V (Ratio.primitive V)) T := by
  have hd := g.kernel.den g.posA g.pos hT
  have hn : ContinuousAt (fun z => 4*A-z/V^2) T :=
    continuousAt_const.sub (continuousAt_id.div_const _)
  unfold Ratio.tide
  exact hn.div (continuousAt_const.mul
    (continuousAt_const.sub (continuousAt_const.mul hn))) (mul_pos (by norm_num) hd).ne'

theorem magnetic_continuous (G F bG : ℝ) {bF : ℝ} (hf : bF < 0)
    (b : ℝ) (hb : 0 < b) :
    ContinuousAt (Vacuum.readout G F bG bF) b :=
  (Vacuum.readout_hasDerivAt G F bG (hf.trans hb)).continuousAt

/-- The basis slopes for the two magnetic fluid states use the
corresponding projections of G and F. The sign of S₂,₋ is retained. -/
structure MagneticBasis where
  G : ℝ
  F : ℝ
  bG : ℝ
  bF : ℝ
  decaying : bF < 0

def MagneticBasis.value (m : MagneticBasis) : ℝ → ℝ :=
  Vacuum.readout m.G m.F m.bG m.bF

theorem MagneticBasis.continuity (m : MagneticBasis) :
    ∀ b : ℝ, 0 < b → ContinuousAt m.value b :=
  magnetic_continuous _ _ _ m.decaying

/-- All four fixed-crossing readouts. The indices in the magnetic laws
are n = ℓ(ℓ+1)−1+σ, hence 6 and 4 for ℓ=2. -/
structure Readouts (s : ℕ → Tail) (A L P M : ℕ → ℝ → ℝ) (R : ℝ → ℝ)
    (V H c I l₀ p₀ m₀ : ℝ) (plus minus : MagneticBasis) : Prop where
  geometry : Ratio.Geometry (R 0) V H c
  dipole : Crossing (Law.axial 1 2) A (fun n => (s n).t) R (fun n => (s n).i) I
    (fun z => Matching.dipoleInertia (R 0) z H)
  electric : Crossing Law.electric A (fun n => (s n).t) R L l₀
    (Ratio.tide (R 0) V (Ratio.primitive V))
  static : Crossing (Law.axial 1 6) A (fun n => (s n).t) R P p₀ plus.value
  irrotational : Crossing (Law.axial (-1) 4) A (fun n => (s n).t) R M m₀ minus.value

/-- The four observed endpoint limits follow from the spin limit,
without assumed convergence of any of the four crossing values.
Each estimate on a tide only needs to hold near its limiting value. -/
theorem SpinSequence.responses {s : ℕ → Tail} {A e h L P M : ℕ → ℝ → ℝ}
    {R : ℝ → ℝ} {K δ D V H c I l₀ p₀ m₀ r C : ℝ} {plus minus : MagneticBasis}
    (q : SpinSequence s e K δ)
    (p : ∀ᶠ n in atTop, Passage (A n) (s n).t (e n) (h n) R D)
    (rd : Readouts s A L P M R V H c I l₀ p₀ m₀ plus minus)
    (hi : 0 < I)
    (hr : 0 < r) (hC : 0 ≤ C)
    (dL : ∀ᶠ n in atTop, (s n).LocalRate (L n) l₀ r C 6)
    (dP : ∀ᶠ n in atTop, (s n).LocalRate (P n) p₀ r C 5)
    (dM : ∀ᶠ n in atTop, (s n).LocalRate (M n) m₀ r C 5) :
    Tendsto (fun n => (s n).i (s n).stop) atTop (𝓝 I) ∧
    Tendsto (fun n => L n (s n).stop) atTop (𝓝 l₀) ∧
    Tendsto (fun n => P n (s n).stop) atTop (𝓝 p₀) ∧
    Tendsto (fun n => M n (s n).stop) atTop (𝓝 m₀) := by
  have low := rd.geometry.low
  have i₀ := rd.dipole.tendsto p q.crossing low (fun _ _ _ =>
    ⟨2/3,by norm_num,Law.axial_regular (by norm_num) 1⟩) (inertia_continuous rd.geometry)
  have L₀ := rd.electric.tendsto p q.crossing low (fun d _ hd =>
    ⟨4*d^2/3,by positivity,Law.electric_regular hd⟩) (tide_continuous rd.geometry)
  have P₀ := rd.static.tendsto p q.crossing low (fun _ _ _ =>
    ⟨6/3,by norm_num,Law.axial_regular (by norm_num) 1⟩) plus.continuity
  have M₀ := rd.irrotational.tendsto p q.crossing low (fun _ _ _ =>
    ⟨4/3,by norm_num,Law.axial_regular (by norm_num) (-1)⟩) minus.continuity
  have hq : Minimizing s K δ I := ⟨hi,q.estimates,q.spin,i₀⟩
  exact hq.i_love_q_magnetic hr hC L₀ P₀ M₀ dL dP dM

end KerrGaps.Rigidity
