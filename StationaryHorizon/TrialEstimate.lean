import StationaryHorizon.TrialConstraints
import StationaryHorizon.GridCost

open MeasureTheory Set
open scoped NNReal

namespace StationaryHorizon

theorem trial_section (n : ℕ) (j : Bool) (c : FourW) :
    ((quadLaw wiener).prod (quadLaw wiener)).real {p | trialMap (c,p) ∈ cellTrial n j}
      ≤ cellBound n (cellRadius c) := by
  have hm := (wedge_measurable (cellRadius c) 2 n).prod
    (survives_open n (cellRadius c)).measurableSet
  unfold cellBound
  rw [← measureReal_prod_prod,← ((wedgePair_law j).prod rightPath_law).measureReal_preimage
    hm.nullMeasurableSet,measureReal_def,measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (trial_constraints_ae c n j))

theorem trial_estimate (n : ℕ) (j : Bool) :
    ((quadLaw wiener).prod (quadLaw wiener)).real (cellTrial n j) ≤
      ∫ p, cellBound n (cellRadius p) ∂quadLaw wiener := by
  let S := trialMap ⁻¹' cellTrial n j
  let μ := quadLaw wiener
  have hs : MeasurableSet S := trialMap_law.measurable (cellTrial_measurable n j)
  have hi : Integrable (S.indicator (1 : FourW × FourW × FourW → ℝ)) (μ.prod (μ.prod μ)) :=
    (integrable_const (1:ℝ)).indicator hs
  have hb : Integrable (fun p => cellBound n (cellRadius p)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((cellBound_mono n).measurable.comp cellRadius_measurable).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (cellBound_nonneg _ _)]
    exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one
  rw [← trialMap_law.measureReal_preimage (cellTrial_measurable n j).nullMeasurableSet,
    ← integral_indicator_one hs,integral_prod _ hi]
  apply integral_mono hi.integral_prod_left hb
  intro x
  have hm : MeasurableSet {y | (x,y) ∈ S} := hs.preimage (measurable_const.prodMk measurable_id)
  refine le_trans ?_ (trial_section n j x)
  change _ ≤ (μ.prod μ).real {y | (x,y) ∈ S}
  rw [← integral_indicator_one hm]
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => by
    by_cases h : (x,y) ∈ S <;> simp [indicator,h]))

end StationaryHorizon
