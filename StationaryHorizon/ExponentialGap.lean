import StationaryHorizon.GaussianConvolution
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Real Set

namespace StationaryHorizon

variable {t ξ z : ℝ}

/-- Integration against the waiting time, shifted by the barrier z. -/
theorem exponential_shift (hξ : 0 < ξ) (z : ℝ) (f : ℝ → ℝ) :
    (∫ y, f (z+y) ∂expMeasure ξ) =
      exp (ξ*z) * ∫ u in Ioi z, ξ * exp (-(ξ*u)) * f u := by
  change (∫ y, f (z+y) ∂volume.withDensity (exponentialPDF ξ)) = _
  have hm : Measurable (exponentialPDF ξ) := (measurable_exponentialPDFReal ξ).ennreal_ofReal
  have hf : ∀ᵐ y ∂volume, exponentialPDF ξ y < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hf,
    ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self
      ((Ioi z).indicator (fun u => ξ * exp (-(ξ*u)) * f u)) z (μ := volume),
    ← integral_const_mul]
  apply integral_congr_ae
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    simp [ae_iff]
  filter_upwards [hne] with y hy
  rw [smul_eq_mul]
  rcases hy.lt_or_gt with h | h
  · rw [exponentialPDF_of_neg h, ENNReal.toReal_zero, zero_mul, indicator_of_notMem
      (show z + y ∉ Ioi z by simp [h.le]), mul_zero]
  · rw [exponentialPDF_of_nonneg h.le, ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem (show z+y ∈ Ioi z by simp [h])]
    rw [← mul_assoc, mul_left_comm (exp _), ← exp_add,
      show ξ*z + -(ξ*(z+y)) = -(ξ*y) by ring]

theorem maximum_minus_exponential (ht : 0 < t) (hξ : 0 < ξ) (hz : 0 ≤ z)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ b : ℝ, 0 ≤ b → μ.real (Iic b) = maximumFormula t ξ b) :
    ((expMeasure ξ).prod μ).real {p : ℝ × ℝ | max (p.2-p.1) 0 ≤ z} =
      incrementFormula t ξ z := by
  let _ : IsProbabilityMeasure (expMeasure ξ) := isProbabilityMeasure_expMeasure hξ
  let S := {p : ℝ × ℝ | max (p.2-p.1) 0 ≤ z}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  let f := S.indicator (1 : ℝ × ℝ → ℝ)
  have hi : Integrable f ((expMeasure ξ).prod μ) := (integrable_const _).indicator hs
  rw [← integral_indicator_one hs]
  change (∫ p, f p ∂(expMeasure ξ).prod μ) = _
  rw [integral_prod _ hi]
  have he (y : ℝ) : (∫ x, f (y,x) ∂μ) = μ.real (Iic (z+y)) := by
    rw [← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with x
    simp [f, S, Set.indicator, max_le_iff, hz, sub_le_iff_le_add]
  change (∫ y, (∫ x, f (y,x) ∂μ) ∂expMeasure ξ) = _
  simp_rw [he]
  rw [exponential_shift hξ z (fun u => μ.real (Iic u))]
  have heq : ∀ᵐ u ∂volume.restrict (Ioi z),
      ξ * exp (-(ξ*u)) * μ.real (Iic u) = ξ * exp (-(ξ*u)) * maximumFormula t ξ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hm u (hz.trans (le_of_lt hu))]
  rw [integral_congr_ae heq, incrementFormula_convolution ht hξ hz, ← mul_assoc,
    ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- CDF of the positive part of a Brownian maximum minus an independent
exponential variable, given the reflection formula for the maximum. -/
theorem independent_gap_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M E : Ω → ℝ}
    (ht : 0 < t) (hξ : 0 < ξ) (hz : 0 ≤ z)
    (hM : Measurable M) (hE : Measurable E) (hi : IndepFun E M P)
    (he : HasLaw E (expMeasure ξ) P)
    (hm : ∀ b : ℝ, 0 ≤ b → P.real {ω | M ω ≤ b} = maximumFormula t ξ b) :
    P.real {ω | max (M ω - E ω) 0 ≤ z} = incrementFormula t ξ z := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hM.aemeasurable).mp hi
  rw [he.map_eq] at hprod
  have hs : MeasurableSet {p : ℝ × ℝ | max (p.2-p.1) 0 ≤ z} :=
    measurableSet_le (by fun_prop) measurable_const
  have : IsProbabilityMeasure (P.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  refine Eq.trans ?_ (maximum_minus_exponential ht hξ hz (P.map M) ?_)
  · rw [← hprod, measureReal_def, measureReal_def, Measure.map_apply (hE.prodMk hM) hs]
    rfl
  · intro b hb
    rw [measureReal_def, Measure.map_apply hM measurableSet_Iic]
    exact hm b hb

end StationaryHorizon
