import StationaryHorizon.DyadicRestart

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace StationaryHorizon

theorem fixed_past_restart {ξ : ℝ} (hξ : 0 < ξ) {u : WienerPath}
    (hu : 0 < maximumPast ξ u) {A : Set WienerPath} (hA : MeasurableSet A) :
    wiener {v | onsetMark (independentGap ξ (u,v)) ∈ A} = restartLaw (2*ξ) A := by
  let X := fun v : WienerPath => driftDriver (2*ξ) (unitScale 4 v)
  have h₄ := unitScale_preserves (by norm_num : (0:ℝ≥0) < 4)
  have hd : MeasurePreserving (driftDriver (2*ξ)) wiener (driverLaw (2*ξ)) :=
    ⟨measurable_driftDriver _,rfl⟩
  have hx : HasLaw X (driverLaw (2*ξ)) wiener := (hd.comp h₄).hasLaw
  have hr := delayed_restart (W := fun _ => -maximumPast ξ u) hx
    (.of_forall fun _ => neg_neg_of_pos hu) (indepFun_const_left _ _) measurable_const
    (by positivity)
  have he := hr.2 MeasurableSet.univ hA
  simpa [independentGap,X] using he

/-- Conditioning on the entire past, rather than just the height of
the barrier, leaves the post-separation law unchanged. -/
theorem past_restart_factor {ξ : ℝ} (hξ : 0 < ξ)
    {B A : Set WienerPath} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    doubleWiener {p | p.1 ∈ B ∧ onsetMark (independentGap ξ p) ∈ A} =
      doubleWiener {p | p.1 ∈ B} * restartLaw (2*ξ) A := by
  have hs : MeasurableSet {p : WienerPair | p.1 ∈ B} := hB.preimage measurable_fst
  have hm := (onsetMark_measurable.comp (measurable_independentGap ξ)) hA
  have hh : MeasurableSet {p : WienerPair | p.1 ∈ B ∧ onsetMark (independentGap ξ p) ∈ A} :=
    hs.inter hm
  rw [doubleWiener,Measure.prod_apply hh,Measure.prod_apply hs,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
  apply lintegral_congr_ae
  filter_upwards [maximumPast_pos hξ] with u hu
  change wiener {v | u ∈ B ∧ onsetMark (independentGap ξ (u,v)) ∈ A} =
    wiener {v | u ∈ B} * restartLaw (2*ξ) A
  by_cases hb : u ∈ B
  · simpa [hb] using fixed_past_restart hξ hu hA
  · simp [hb]

end StationaryHorizon
