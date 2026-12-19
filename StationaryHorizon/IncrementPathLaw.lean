import StationaryHorizon.GapDriver

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

theorem gap_driver_eq (a ξ : ℝ) {p : Fin 2 → PinnedPath} (hq : queue_domain (p 0) (p 1)) :
    rightIncrement (horizon 2 p 0) (horizon 2 p 1) =
      independentGap ξ (inputHalves a ξ p) := by
  have hc : Continuous (inputDiff p) := (p 1).val.continuous.sub (p 0).val.continuous
  ext t
  change (queue (p 0,p 1)).2 t - p 0 t =
    max (recordValue (driftDriver (2*ξ) (unitScale 4 (inputHalves a ξ p).2)) t -
      maximumPast ξ (inputHalves a ξ p).1) 0
  rw [future_record,past_window]
  refine Eq.trans ?_ (pastMax_split hc (queue_tail hq) t.2)
  rw [queue_phi hq]
  unfold inputDiff
  ring

/-- The entire forward difference path has a representation using
an independent exponential level and drifted Brownian driver. -/
theorem HorizonLaws.rightIncrement_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (a : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasLaw (fun ω => rightIncrement (G ω a) (G ω (a+ξ)))
      (doubleWiener.map (independentGap ξ)) P := by
  let b : Fin 2 → ℝ := ![a,a+ξ]
  have hb : StrictMono b := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    rw [hi,hj]
    exact lt_add_of_pos_right _ hξ
  obtain ⟨ν,hν,hw,hl⟩ := h 2 b hb
  let R := fun p : Fin 2 → PinnedPath => rightIncrement (p 0) (p 1)
  have hpair : Measurable (fun p : Fin 2 → PinnedPath => (p 0,p 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm : Measurable R := rightIncrement_measurable.comp hpair
  have he := (show HasLaw R ((profileLaw ν).map R) (profileLaw ν) from
    ⟨hm.aemeasurable,rfl⟩).comp hl
  have hp := inputHalves_law (a := a) (ξ := ξ) (hw 0) (hw 1)
  refine ⟨he.aemeasurable,he.map_eq.trans ?_⟩
  change ((Measure.pi ν).map (horizon 2)).map R =
    (wiener.prod wiener).map (independentGap ξ)
  rw [← hp.map_eq,Measure.map_map hm (measurable_horizon 2),
    Measure.map_map (measurable_independentGap ξ) hp.measurable]
  apply Measure.map_congr
  have hs (i : Fin 2) := (measurePreserving_eval ν i).quasiMeasurePreserving.ae
    (brownian_slope (hw i))
  filter_upwards [hs 0,hs 1] with p h₁ h₂
  exact gap_driver_eq a ξ (p := p) (queue_slopes h₁ h₂
    (mul_lt_mul_of_pos_left (hb (show 0 < (1:Fin 2) by decide)) two_pos)).1

end
end StationaryHorizon
