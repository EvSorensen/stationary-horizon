import StationaryHorizon.D5Formula
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

theorem standardNormalCDF_deriv (u : ℝ) :
    HasDerivAt standardNormalCDF (gaussianPDFReal 0 1 u) u := by
  let f := gaussianPDFReal 0 1
  have hi : Integrable f := integrable_gaussianPDFReal _ _
  have he : standardNormalCDF = fun v => (∫ x in (0:ℝ)..v, f x) + ∫ x in Iic 0, f x := by
    funext v
    rw [standardNormalCDF, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [he]
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem standardNormalPDF_deriv (u : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  convert ((((hasDerivAt_id' u).pow 2).neg.div_const 2).exp.const_mul (1 / √(2*π))) using 1
  · funext x
    simp only [Pi.neg_apply, Pi.pow_apply, one_div]
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

/-- The reflection formula for the maximum of a Brownian motion with
variance rate two and drift ξ, evaluated at a nonnegative barrier. -/
def maximumFormula (t ξ z : ℝ) : ℝ :=
  standardNormalCDF ((z-ξ*t) / √(2*t)) -
    exp (ξ*z) * standardNormalCDF (-(z+ξ*t) / √(2*t))

def weightedIncrement (t ξ z : ℝ) : ℝ :=
  exp (-(ξ*z)) * standardNormalCDF ((z-ξ*t) / √(2*t)) +
    (1+ξ*z+ξ^2*t) * standardNormalCDF (-(z+ξ*t) / √(2*t)) -
    ξ*√(2*t)*gaussianPDFReal 0 1 (-(z+ξ*t) / √(2*t))

variable {t : ℝ}

theorem gaussian_tilt (ht : 0 < t) (ξ z : ℝ) :
    exp (-(ξ*z)) * gaussianPDFReal 0 1 ((z-ξ*t) / √(2*t)) =
    gaussianPDFReal 0 1 (-(z+ξ*t) / √(2*t)) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
  rw [mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

theorem weightedIncrement_eq (ht : 0 < t) (ξ z : ℝ) :
    weightedIncrement t ξ z = exp (-(ξ*z)) * incrementFormula t ξ z := by
  have hs : √(2*t) / √(2*π) = √(t/π) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  unfold weightedIncrement incrementFormula
  rw [mul_add (exp _), ← mul_assoc (exp _) (exp _), ← exp_add, neg_add_cancel,
    exp_zero, one_mul]
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_pow, neg_sq,
    Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
  rw [← hs, show -( (z + ξ * t)^2 / (2*t)) / 2 = -((z+ξ*t)^2)/(4*t) by ring]
  ring

theorem weightedIncrement_deriv (ht : 0 < t) (ξ z : ℝ) :
    HasDerivAt (weightedIncrement t ξ)
      (-(ξ * exp (-(ξ*z)) * maximumFormula t ξ z)) z := by
  let s := √(2*t)
  have hs : s ≠ 0 := by unfold s; positivity
  have hi := hasDerivAt_id' z
  have ha := (hi.sub_const (ξ*t)).div_const s
  have hb := (hi.add_const (ξ*t)).neg.div_const s
  have he := (hi.const_mul ξ).neg.exp
  have hc := ((hi.const_mul ξ).const_add 1).add_const (ξ^2*t)
  have hd := ((he.mul ((standardNormalCDF_deriv _).comp z ha)).add
    (hc.mul ((standardNormalCDF_deriv _).comp z hb))).sub
    (((standardNormalPDF_deriv _).comp z hb).const_mul (ξ*s))
  convert hd using 1
  · rfl
  unfold maximumFormula
  simp only [Function.comp_apply, Pi.neg_apply, mul_one]
  rw [show exp (-(ξ*z)) * (gaussianPDFReal 0 1 ((z-ξ*t) / s) * (1 / s)) =
      gaussianPDFReal 0 1 (-(z+ξ*t) / s) * (1 / s) by rw [← mul_assoc, gaussian_tilt ht]]
  rw [mul_sub, ← mul_assoc (ξ * exp _) (exp _), mul_assoc ξ (exp _) (exp _),
    ← exp_add, neg_add_cancel, exp_zero, mul_one]
  unfold s
  field_simp
  ring

end
end StationaryHorizon
