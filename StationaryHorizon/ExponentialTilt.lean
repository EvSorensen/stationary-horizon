import StationaryHorizon.GridCellRates
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

/-- Change the rate of one exponential coordinate. -/
def expTilt (r s x : ℝ) := ENNReal.ofReal (s/r * exp ((r-s)*x))

theorem expTilt_measurable (r s : ℝ) : Measurable (expTilt r s) := by
  unfold expTilt
  fun_prop

theorem exp_tilt_law {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    expMeasure s = (expMeasure r).withDensity (expTilt r s) := by
  change (volume : Measure ℝ).withDensity (exponentialPDF s) =
    ((volume : Measure ℝ).withDensity (exponentialPDF r)).withDensity _
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [← withDensity_mul _ hm (expTilt_measurable r s)]
  congr 1
  funext x
  rw [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,expTilt,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_mul_mul_comm,← exp_add,show -(r*x)+(r-s)*x = -(s*x) by ring]
    field_simp
  · rw [exponentialPDF_of_neg (lt_of_not_ge hx),exponentialPDF_of_neg (lt_of_not_ge hx),zero_mul]

theorem exp_tilt_pi {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => expMeasure s) =
      (Measure.pi (fun _ : ι => expMeasure r)).withDensity
        (fun x => ∏ i, expTilt r s (x i)) := by
  classical
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  apply Measure.pi_eq
  intro A hA
  let f (i : ι) := (A i).indicator (expTilt r s)
  have hf (i) : Measurable (f i) := (expTilt_measurable r s).indicator (hA i)
  have hm := MeasurableSet.pi (countable_univ (α := ι)) (fun i _ => hA i)
  rw [withDensity_apply _ hm,← lintegral_indicator hm]
  have he (x : ι → ℝ) :
      (Set.pi univ A).indicator (fun z => ∏ i, expTilt r s (z i)) x = ∏ i, f i (x i) := by
    by_cases hx : x ∈ Set.pi univ A
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i trivial) _).symm
    rw [indicator_of_notMem hx]
    simp only [Set.mem_pi,mem_univ,true_implies] at hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [he]
  have hi := iIndepFun_pi (μ := fun _ : ι => expMeasure r) (X := f)
    (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [(measurePreserving_eval (fun _ : ι => expMeasure r) i).lintegral_comp (hf i),
    exp_tilt_law hr hs,withDensity_apply _ (hA i)]
  exact lintegral_indicator (hA i) _

end

end StationaryHorizon
