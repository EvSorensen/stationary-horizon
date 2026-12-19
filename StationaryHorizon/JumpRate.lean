import StationaryHorizon.GaussianPrimitive

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace StationaryHorizon

theorem standardNormalCDF_neg (u : ℝ) :
    standardNormalCDF (-u) = 1 - standardNormalCDF u := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have he : standardNormalCDF (-u) = (gaussianReal 0 1).real (Ioi u) := by
    rw [standardNormalCDF, measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
    nth_rw 1 [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-u) = Ici u by ext; simp]
  rw [he, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, standardNormalCDF]

theorem incrementFormula_zero (t ξ : ℝ) :
    incrementFormula t ξ 0 =
      (2 + ξ^2*t) * standardNormalCDF (-(ξ*t)/√(2*t)) -
      ξ*√(t/π)*exp (-((ξ*t)^2)/(4*t)) := by
  simp only [incrementFormula, zero_sub, mul_zero, zero_add, add_zero, exp_zero, one_mul]
  ring

/-- Derivative of the zero-gap mass with respect to the direction
spacing at zero. Its negative gives the expected jump intensity. -/
theorem incrementFormula_rate {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ => incrementFormula t ξ 0) (-2 * √(t/π)) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hc := (((hi.pow 2).mul_const t).const_add 2)
  have hb := ((hi.mul_const t).neg.div_const √(2*t))
  have he := ((((hi.mul_const t).pow 2).neg.div_const (4*t)).exp)
  have hd := (hc.mul ((standardNormalCDF_deriv _).comp 0 hb)).sub
    ((hi.mul_const √(t/π)).mul he)
  simp_rw [incrementFormula_zero]
  convert hd using 1
  · rfl
  simp only [Pi.neg_apply, Pi.pow_apply, Function.comp_apply, show (2:ℕ)-1 = 1 by decide, pow_one,
    zero_mul, mul_zero, zero_div,
    neg_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, one_mul, mul_one,
    gaussianPDFReal, sub_zero, NNReal.coe_one, exp_zero]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div ht.le]
  have hs : 0 < √π := by positivity
  field_simp
  rw [Real.sq_sqrt ht.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem zeroGap_rate {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ξ => (1 - incrementFormula t ξ 0) / ξ) (𝓝[>] 0)
      (𝓝 (2 * √(t/π))) := by
  have he : 1 - incrementFormula t 0 0 = 0 := by
    have h := standardNormalCDF_neg 0
    rw [neg_zero] at h
    rw [incrementFormula_zero]
    simp only [zero_mul, neg_zero, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
    linarith
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((incrementFormula_rate ht).const_sub 1)).2
  simp only [neg_mul, neg_neg] at hs
  refine hs.congr' (.of_forall fun ξ => ?_)
  simp only [slope_def_field, he, sub_zero]

end StationaryHorizon
