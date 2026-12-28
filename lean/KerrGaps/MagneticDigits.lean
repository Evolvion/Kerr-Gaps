import KerrGaps.MagneticResidual

/-!
# Magnetic readout at the limiting uniform sphere

All values refer to the exterior normalization G − S F. In the
irrotational channel the positive observable is the magnitude −S.
-/

noncomputable section
namespace KerrGaps.Uniform.Digits

open Set Sharp Sharp.Exterior Rigidity Rigidity.Magnetic AxialCheck

theorem basis_coefficient : coeff (5/3) ∈
    Icc (45343788562119576184/10^20) (45343788562119576185/10^20) := by
  have he : Real.log (1-2*(1/3*(4/3))) = -2*Real.log 3 := by
    rw [show (1:ℝ)-2*(1/3*(4/3)) = ((3:ℝ)^2)⁻¹ by norm_num,
      Real.log_inv,Real.log_pow]
    norm_num
  rw [coeff, C, Orbit.at_join.1, Orbit.at_join.2, Magnetic.ratio, he]
  constructor <;> linarith only [logarithm.1,logarithm.2]

theorem static_read : Orbit.staticValue = read 1 (5/3) (static.core (5/3)) := by
  rw [Channel.core,Power.profile,show Tube.coord (5/3)=1/3 by norm_num [Tube.coord]]
  rfl

theorem irrotational_read :
    Orbit.irrotationalValue = read (-1) (5/3) (irrotational.core (5/3)) := by
  rw [Channel.core,Power.profile,show Tube.coord (5/3)=1/3 by norm_num [Tube.coord]]
  rfl

theorem basis_weight : Magnetic.D (5/3) = 5120/2187 := by
  rw [Magnetic.D,Orbit.at_join.1,Orbit.at_join.2]
  norm_num

theorem static_value : Orbit.staticValue ∈
    Ioo (73794716711582044/10^18) (73794716711582045/10^18) := by
  have hb := static_ok.join join_plus
  norm_num [Enclosure.scale] at hb
  have h : static.core (5/3)-1 ∈
      Icc (178742245335500833606/10^21) (178742245335500833608/10^21) := by
    constructor <;> linarith only [hb.1,hb.2]
  have hl := mul_le_mul basis_coefficient.1 h.1 (by norm_num)
    (by linarith only [basis_coefficient.1])
  have hu := mul_le_mul basis_coefficient.2 h.2 (by linarith only [h.1]) (by norm_num)
  rw [static_read,Magnetic.read,growth_plus,Orbit.at_join.2,basis_weight, show (3:ℝ)*(1/3)=1 by norm_num]
  have hd : 0 < 5120/2187+coeff (5/3)*(static.core (5/3)-1) := by linarith only [hl]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [hu,h.1]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [hl,h.2]

theorem irrotational_value : -Orbit.irrotationalValue ∈
    Ioo (537746674781481304/10^18) (537746674781481305/10^18) := by
  have hb := irrotational_ok.join join_minus
  norm_num [Enclosure.scale] at hb
  have h : 3-irrotational.core (5/3) ∈
      Icc (1012129860233176263853/10^21) (1012129860233176263854/10^21) := by
    constructor <;> linarith only [hb.1,hb.2]
  have hl := mul_le_mul basis_coefficient.1 h.1 (by norm_num)
    (by linarith only [basis_coefficient.1])
  have hu := mul_le_mul basis_coefficient.2 h.2 (by linarith only [h.1]) (by norm_num)
  rw [irrotational_read,Magnetic.read,growth_minus,Orbit.at_join.1,basis_weight,
    show (5:ℝ)/3+4/3=3 by norm_num,← neg_div,neg_sub]
  have hd : 0 < 5120/2187+coeff (5/3)*(irrotational.core (5/3)-3) := by linarith only [hu]
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith only [hl,h.1]
  · apply (div_lt_iff₀ hd).mpr
    linarith only [hu,h.2]

end KerrGaps.Uniform.Digits
