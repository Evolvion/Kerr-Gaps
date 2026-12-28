import KerrGaps.MagneticDigits

/-!
# Magnetic vacuum continuation

Invert each readout on the whole exterior segment. The irrotational
readout is negative, so positivity of its continued slope requires a
separate estimate.
-/

noncomputable section
namespace KerrGaps.Uniform.MagneticArc

open Set Filter Sharp Rigidity Rigidity.Magnetic
open Sharp.Exterior (C H_center V_center C_center)
open scoped Topology

def outer (σ S a : ℝ) := grow σ a + S * D a / (1-coeff a*S)

variable {a S σ b : ℝ}

theorem zone (ha : a ∈ Ioc (1:ℝ) (5/3)) : Zone a := by
  refine ⟨ha.1,ha.2,?_⟩
  nlinarith only [V_pos ha.1, V_square ha.1, ha.1,ha.2]

theorem pos_den (ha : a ∈ Ioc (1:ℝ) (5/3)) (hu : S < 1/10) :
    0 < 1-coeff a*S := by
  have f := zone ha
  have hc : coeff a < 5 :=
    ((le_abs_self _).trans (f.coeff_le)).trans_lt
      ((pow_le_pow_left₀ (V_pos ha.1).le f.small 5).trans_lt (by norm_num))
  linarith only [mul_lt_mul_of_pos_left hu (coeff_bounds ha.1).1,hc]

theorem pos_plus (ha : a ∈ Ioc (1:ℝ) (5/3)) :
    0 < outer 1 Orbit.staticValue a :=
  add_pos (grow_pos (.inl rfl) ha.1)
    (div_pos (mul_pos (by linarith only [Digits.static_value.1]) (D_pos ha.1))
      (pos_den ha (by linarith only [Digits.static_value.2])))

theorem pos_minus (ha : a ∈ Ioc (1:ℝ) (5/3)) :
    0 < outer (-1) Orbit.irrotationalValue a := by
  have g := Bridge.vacuum_geometry ha.1
  have hh := g.posH
  have hd : H a*D a < 1 := by
    rw [D]
    linarith only [mul_le_mul (pow_le_pow_left₀ g.posC.le (g.outer ha.2).2.1 3)
      (pow_le_pow_left₀ g.pos.le (zone ha).small 2) (pow_pos g.pos 2).le (by norm_num)]
  have he : H a*grow (-1) a = 1 := by
    rw [growth_minus,H]
    linarith only [g.vac]
  have hg : D a < grow (-1) a := lt_of_mul_lt_mul_left (hd.trans_eq he.symm) hh.le
  have hs : Orbit.irrotationalValue < 0 := by linarith only [Digits.irrotational_value.1]
  have hz : 1 < 1-coeff a*Orbit.irrotationalValue :=
    by linarith only [mul_neg_of_pos_of_neg (coeff_bounds ha.1).1 hs]
  rw [outer]
  apply neg_lt_iff_pos_add.mp
  rw [← neg_div,div_lt_iff₀ (by linarith : 0 < 1-coeff a*Orbit.irrotationalValue)]
  linarith only [hg,mul_pos (grow_pos (.inr rfl) ha.1) (sub_pos.mpr hz),
    mul_pos (by linarith only [Digits.irrotational_value.2] :
      0 < Orbit.irrotationalValue+1) (D_pos ha.1)]

theorem rate (hs : State σ) (ha : a ∈ Ioc (1:ℝ) (5/3)) (hu : S < 1/10) :
    HasDerivAt (outer σ S) (contactRate σ (5+σ) a (outer σ S a) (V a)) a := by
  have g := Bridge.vacuum_geometry ha.1
  have hv := g.pos
  have hd := pos_den ha hu
  have e := axial_field hs ha.1 (outer σ S a) (V a)
  rw [Law.axial_eq,sub_self,mul_zero,zero_mul,add_zero] at e
  have hφ : Axial.rate σ (5+σ) a (outer σ S a) (V a) = phi σ a (outer σ S a) :=
    (div_left_inj' g.posA.ne').mp e
  apply ((grow_deriv hs ha.1).fun_add (((D_deriv ha.1).const_mul S).div
    (((coeff_deriv ha.1).mul_const S).const_sub 1) hd.ne')).congr_deriv
  rw [contactRate,hφ,(Ceiling.vacuum_delta hv g.vac).1,phi,outer,add_sub_cancel_left]
  generalize he : 1-coeff a*S = z at hd ⊢
  field_simp
  ring

theorem at_join (hs : State σ) (hb : 0 ≤ b) (he : S = Magnetic.read σ (5/3) b) :
    outer σ S (5/3) = b := by
  have ha : (1:ℝ) < 5/3 := by norm_num
  have hn := denominator hs ha hb
  obtain ⟨hp,hq⟩ := read_id hs ha hb
  have hz : 0 < 1-coeff (5/3)*Magnetic.read σ (5/3) b := hp.symm ▸ div_pos (D_pos ha) hn
  rw [outer,he,add_comm,← eq_sub_iff_add_eq,div_eq_iff hz.ne',mul_comm,← hq,mul_comm]

theorem static_arc : static.Exterior (outer 1 Orbit.staticValue) where
  pos _ ha := pos_plus ha
  law _ ha := by
    simpa only [static, show (5:ℝ)+1=6 by norm_num] using rate (.inl rfl) ha
      (show Orbit.staticValue < 1/10 by linarith only [Digits.static_value.2])
  join := at_join (.inl rfl) (static.core_pos (by constructor <;> norm_num)).le Digits.static_read

theorem irrotational_arc : irrotational.Exterior (outer (-1) Orbit.irrotationalValue) where
  pos _ ha := pos_minus ha
  law _ ha := by
    simpa only [irrotational, show (5:ℝ)+ -1=4 by norm_num] using rate (.inr rfl) ha
      (show Orbit.irrotationalValue < 1/10 by linarith only [Digits.irrotational_value.1])
  join := at_join (.inr rfl) (irrotational.core_pos (by constructor <;> norm_num)).le
    Digits.irrotational_read

theorem center {p : Region.Path} {r : ℝ} (f : Region.Flow p r) (σ S : ℝ) :
    Tendsto (fun x => outer σ S (p.A x)) atBot (𝓝 (2+σ)) := by
  have hl := (ratio_deriv (by norm_num : (0:ℝ) < 1/2)).continuousAt.tendsto.comp (C_center f)
  rw [ratio_zero] at hl
  have hg := (f.centerA.const_mul (2+σ)).sub ((V_center f).const_mul (1+2*σ))
  have hd := (((H_center f).pow 2).const_mul 5).mul ((V_center f).pow 5)
  have he := hg.add ((hd.const_mul S).div ((hl.mul_const S).const_sub 1) (by norm_num))
  simpa only [outer,grow,D,coeff, Pi.div_apply, Function.comp_def, mul_one, zero_pow (by decide : 5 ≠ 0),
    mul_zero,zero_mul,sub_zero,zero_div,add_zero] using he

theorem order (hs : State σ) (ha : a ∈ Ioc (1:ℝ) (5/3)) (hb : 0 < b) (hu : S < 1/10)
    (h : 0 < σ*(b-outer σ S a)) : σ*S < σ*Magnetic.read σ a b := by
  have hd := pos_den ha hu
  have hn := denominator hs ha.1 hb.le
  have he : σ*Magnetic.read σ a b - σ*S =
      (1-coeff a*S)*(σ*(b-outer σ S a))/(D a+coeff a*(b-grow σ a)) := by
    rw [Magnetic.read,outer]
    generalize he : 1-coeff a*S = z at hd ⊢
    generalize hk : D a+coeff a*(b-grow σ a) = u at hn ⊢
    field_simp
    subst z u
    ring
  exact sub_pos.mp (he.symm ▸ div_pos (mul_pos hd h) hn)

end KerrGaps.Uniform.MagneticArc
