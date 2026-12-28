import KerrGaps.SharpGridModel

/-!
# Matching the seven integer rows to the real comparison

All equalities here are identities, including the two edge values of T.
The scaling factors are independent of the Bernstein coordinate.
-/

noncomputable section
namespace KerrGaps.Sharp.Grid

open Enclosure

def Represents (d : Slice) (t : Triple) (r : Row) (u : ℝ) : Prop :=
  t.z.val (assign d) = u*r.c₀ ∧ t.u.val (assign d) = u*r.c₁ ∧ t.v.val (assign d) = u*r.c₂

variable (d : Slice)

theorem width : w.val (assign d) = 5*d.width := by
  simp only [w, Expr.minus, Expr.times]
  norm_num [A, B, OfNat.ofNat, Expr.val, assign, Slice.width]
  ring

theorem grow (h : 0 < d.a) : Represents d G d.grow (120*d.a^2) := by
  have hf : Spin.coreFlow d.A = d.a*(d.A-3) := by
    unfold Slice.a Slice.s Spin.coreFlow
    ring
  simp only [Represents, G, f, Expr.minus, Expr.times, Expr.plus, Expr.neg]
  norm_num [A, B, a, k, g, Q, L, m, p, OfNat.ofNat, Expr.val, assign,
    Slice.grow, Spin.u₀, Spin.u₁, Spin.u₂, hf]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem mixed (h : 0 < d.a) : Represents d DG d.mixed (120*d.a^2) := by
  obtain ⟨hg,hu,hv⟩ := grow d h
  have hf : Spin.coreFlow d.A = d.a*(d.A-3) := by
    unfold Slice.a Slice.s Spin.coreFlow
    ring
  have hn : d.N = 4*d.a^2 := by unfold Slice.a Slice.N; ring
  have he : N.val (assign d) = d.N := by
    simp only [N, s, Expr.times, Expr.plus]
    norm_num [A, OfNat.ofNat, Expr.val, assign, Slice.N, Slice.s]
    ring
  simp only [Represents, DG, f, Expr.minus, Expr.times, Expr.plus, hg, hu, hv, he]
  norm_num [A, B, a, Q, L, m, OfNat.ofNat, Expr.val, assign,
    Slice.mixed, Spin.J₁, Spin.J₂, Spin.u₁, Spin.u₂, hf, hn]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem jm : Represents d J d.jrow 24 := by
  simp only [Represents, J, N, s, Expr.minus, Expr.times, Expr.plus, Expr.neg]
  norm_num [A, B, k, g, Q, L, m, p, OfNat.ofNat, Expr.val, assign,
    Slice.jrow, Slice.N, Slice.s]
  constructor
  · ring
  constructor <;> ring

theorem nr (T : E) :
    Represents d (negR T) (d.negRow (T.val (assign d))) 60 := by
  simp only [Represents, negR, N, s, Expr.minus, Expr.times, Expr.plus, Expr.neg]
  norm_num [A, dB, dQ, k, g, L, m, p, OfNat.ofNat, Expr.val, assign,
    Slice.negRow, Slice.row₂, Row.combine, Slice.N, Slice.s]
  constructor
  · ring
  constructor <;> ring

theorem mr (T : E) :
    Represents d (margin T) (d.marginRow (T.val (assign d))) 60 := by
  obtain ⟨hr,hu,hv⟩ := nr d T
  simp only [Represents, margin, N, s, Expr.minus, Expr.times, Expr.plus, hr, hu, hv]
  norm_num [A, a, B, Q, k, g, L, m, p, OfNat.ofNat, Expr.val, assign,
    Slice.marginRow, Slice.negRow, Slice.row₁, Row.combine, Slice.N, Slice.s]
  constructor
  · ring
  constructor <;> ring

end KerrGaps.Sharp.Grid
