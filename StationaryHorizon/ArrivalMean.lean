import StationaryHorizon.JumpPoints
import StationaryHorizon.MeanOn

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set Real
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.arrivals_total (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {t : ℝ≥0} (ht : 0 < t)
    {a b : ℝ} (hab : a < b) :
    (fun ω => arrivals (G ω) (arrivalBox t a b)) =ᵐ[P]
      fun ω => totalChanges (directionIncrement G 0 t ω) a b := by
  have ht' : (0:ℝ) < t := ht
  filter_upwards [h.finite_increments hm hd ht' hab,h.order hd] with ω hf ho
  have hmono : Monotone (directionIncrement G 0 t ω) :=
    fun _ _ hst => ho _ _ hst 0 t ht'.le
  have hj := incrementJumps_Ioc ω (hd ω) hmono hf
  have hfin := finite_riseSet hf
  rw [← hj] at hfin
  rw [arrivals_box (hd ω) ho ht hfin,hj,
    totalChanges_ncard hmono (right_directionIncrement hd 0 t ω) hab.le hf]

theorem HorizonLaws.arrivals_mean (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {t : ℝ≥0} (ht : 0 < t)
    {a b : ℝ} (hab : a < b) :
    HasMeanOn P (arrivals ∘ G) (arrivalBox t a b)
      (ENNReal.ofReal ((b-a)*(2 * √(2*(t:ℝ)/π)))) := by
  have he := h.arrivals_total hm hd ht hab
  constructor
  · have hx := measurable_directionIncrement hm 0 t
    exact (Measurable.iSup (fun n => measurable_gridChanges hx n a b)).aemeasurable.congr he.symm
  · refine (lintegral_congr_ae he).trans ?_
    simpa only [sub_zero] using h.expected_changes hm hd (show (0:ℝ) < t from ht) hab

end
end StationaryHorizon
