import StationaryHorizon.PairedLimit
import StationaryHorizon.PairExpectation
import StationaryHorizon.Campbell

open MeasureTheory Filter PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal Topology ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {a b : ℝ} {A B : Set WienerPath}

theorem HorizonLaws.paired_box_factor (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hB : MarkTest B) (hA : MarkTest A) :
    HasMeanOn P (pairedArrivals ∘ G) (pairBox t a b B A)
      (arrivalIntensity (arrivalBox t a b) * (restartLaw 0 B * restartLaw 0 A)) := by
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (measurable_pairGrid hm t hB.measurable hA.measurable n a b).aemeasurable)
    (h.paired_converge hm hd ht hab hB hA),?_⟩
  have hf : arrivalIntensity (arrivalBox t a b) ≠ ∞ := by
    rw [arrivalIntensity_box (show (0:ℝ) < t from ht)]
    exact ENNReal.ofReal_ne_top
  have hc := h.mean_marks_converge hm hd ht hab hA
  have he : (∫⁻ ω, markedArrivals (G ω) (markedBox t a b A) ∂P) =
      arrivalIntensity (arrivalBox t a b) * restartLaw 0 A :=
    (h.box_factor hm hd ht hab hA).2
  rw [he] at hc
  have hl := h.mean_paired_converge hm hd ht hab hB hA
  simp_rw [h.pairGrid_mean hm t hB.measurable hA.measurable _ hab] at hl
  rw [mul_comm (restartLaw 0 B),← mul_assoc]
  exact tendsto_nhds_unique hl (ENNReal.Tendsto.mul hc (.inr (measure_ne_top _ _))
    (dyadic_restart_limit hB hab) (.inr (ENNReal.mul_ne_top hf (measure_ne_top _ _))))

end StationaryHorizon
