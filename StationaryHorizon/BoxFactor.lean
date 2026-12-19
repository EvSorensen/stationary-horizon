import StationaryHorizon.GridMarkLimit
import StationaryHorizon.MarkExpectation
import StationaryHorizon.MarkLimit

open MeasureTheory Filter Set PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {A : Set WienerPath} {a b : ℝ}

theorem HorizonLaws.grid_count_limit (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) :
    Tendsto (fun n => ∫⁻ ω, (gridChanges (fun ξ => G ω ξ t) n a b : ℝ≥0∞) ∂P) atTop
      (𝓝 (arrivalIntensity (arrivalBox t a b))) := by
  have he (n : ℕ) := h.grid_factor hm hd ht MeasurableSet.univ n hab
  have hh := h.mean_marks_converge hm hd ht hab MarkTest.all
  simp_rw [he,measure_univ,mul_one,markedBox,markedArrivals_fst (arrivalBox_measurable _ _ _)] at hh
  have hp := (h.arrival_intensity hm hd (arrivalBox_measurable t a b)).2
  rw [← hp]
  exact hh

theorem dyadic_restart_limit (ha : MarkTest A) (hab : a < b) :
    Tendsto (fun n : ℕ => restartLaw (2*((b-a)/2^n)) A) atTop (𝓝 (restartLaw 0 A)) := by
  have hp := sub_pos.mpr hab
  refine ha.restart_limit ?_ ?_ (fun n => by positivity)
  · have ht : Tendsto (fun n : ℕ => (b-a)/2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using ht.const_mul 2
  · intro n m hnm
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ one_le_two hnm)) two_pos.le

theorem HorizonLaws.box_factor (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hA : MarkTest A) :
    HasMeanOn P (markedArrivals ∘ G) (markedBox t a b A)
      (arrivalIntensity (arrivalBox t a b) * restartLaw 0 A) := by
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (measurable_markGrid hm t hA.measurable n a b).aemeasurable)
    (h.marks_converge hm hd ht hab hA),?_⟩
  have hf : arrivalIntensity (arrivalBox t a b) ≠ ∞ := by
    rw [arrivalIntensity_box (show (0:ℝ) < t from ht)]
    exact ENNReal.ofReal_ne_top
  have hc := h.grid_count_limit hm hd ht hab
  have hl := h.mean_marks_converge hm hd ht hab hA
  simp_rw [h.grid_factor hm hd ht hA.measurable _ hab] at hl
  exact tendsto_nhds_unique hl (ENNReal.Tendsto.mul hc (.inr (measure_ne_top _ _))
    (dyadic_restart_limit hA hab) (.inr hf))

end StationaryHorizon
