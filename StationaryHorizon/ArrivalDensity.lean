import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Real
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

def separationDensity (x : ℝ) := ENNReal.ofReal √(2/(π*x))

def positivePlane : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod volume

def arrivalIntensity : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioi (0:ℝ))).withDensity separationDensity).prod volume

theorem separationDensity_measurable : Measurable separationDensity := by
  unfold separationDensity
  fun_prop

theorem arrivalIntensity_density :
    arrivalIntensity = positivePlane.withDensity (fun p => separationDensity p.1) :=
  prod_withDensity_left separationDensity_measurable

theorem arrivalIntensity_equivalent :
    arrivalIntensity ≪ positivePlane ∧ positivePlane ≪ arrivalIntensity := by
  rw [arrivalIntensity_density]
  refine ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (separationDensity_measurable.comp measurable_fst).aemeasurable ?_⟩
  have hf : ∀ᵐ p ∂positivePlane, 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0:ℝ)))
      (ν := (volume : Measure ℝ))).ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hf] with p hp
  unfold separationDensity
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem integral_separationDensity {t : ℝ} (ht : 0 < t) :
    (∫⁻ x in Ioo (0:ℝ) t, separationDensity x) = ENNReal.ofReal (2 * √(2*t/π)) := by
  let f := fun x : ℝ => √(2/π) * x ^ (-(1/2:ℝ))
  have he (x : ℝ) (hx : 0 < x) : separationDensity x = ENNReal.ofReal (f x) := by
    unfold separationDensity f
    rw [Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
      ← Real.sqrt_div (by positivity),show 2/π/x = 2/(π*x) by ring]
  have hi : IntegrableOn f (Ioo 0 t) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (show -1 < -(1/2:ℝ) by norm_num)).const_mul _
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx.1.le _)
  refine Eq.trans (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun x hx => he x hx.1)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le ht.le]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow,
    show 2*t/π = 2/π*t by ring, Real.sqrt_mul (by positivity)]
  congr 1
  ring

end
end StationaryHorizon
