import StationaryHorizon.GridCellRates
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set Real
open scoped ENNReal

namespace StationaryHorizon

/-- A two-moment bound on an event where opposite exponential
weights cancel. Optimize the elementary square inequality at P(A)/a. -/
theorem opposite_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (ha : MeasurableSet A)
    {f g : Ω → ℝ} (hf : Measurable f) (he : ∀ x ∈ A, f x + g x = 0)
    {a b : ℝ} (ha₀ : 0 < a) (hb₀ : 0 < b)
    (h₁ : ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂P = ENNReal.ofReal a)
    (h₂ : ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂P = ENNReal.ofReal b) :
    (P.real A)^2 ≤ a*b := by
  let t := P.real A / a
  have ht : 0 ≤ t := div_nonneg measureReal_nonneg ha₀.le
  have hbound : ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (2*t)) x ∂P ≤
      ∫⁻ x, ENNReal.ofReal (t^2) * ENNReal.ofReal (exp (f x)) +
        ENNReal.ofReal (exp (g x)) ∂P := by
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : exp (f x) * exp (g x) = 1 := by rw [← exp_add,he x hx,exp_zero]
      apply le_of_mul_le_mul_right _ (exp_pos (f x))
      nlinarith only [sq_nonneg (t*exp (f x)-1),hh]
    rw [indicator_of_notMem hx]
    exact zero_le
  rw [lintegral_indicator ha,setLIntegral_const,lintegral_add_left
    (show Measurable (fun x => ENNReal.ofReal (t^2) * ENNReal.ofReal (exp (f x))) from
      measurable_const.mul hf.exp.ennreal_ofReal),lintegral_const_mul _ hf.exp.ennreal_ofReal,
    h₁,h₂] at hbound
  have hr := ENNReal.toReal_mono (by finiteness) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal ha₀.le,
    ENNReal.toReal_ofReal hb₀.le,← measureReal_def] at hr
  unfold t at hr
  field_simp at hr
  linarith only [hr]

end StationaryHorizon
