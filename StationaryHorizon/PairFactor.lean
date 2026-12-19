import StationaryHorizon.PairDriver

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {a b : ℝ} {A B : Set WienerPath}

/-- The future mark decouples from the whole left increment, including
its separation point. No independence of the two separation points
is asserted. -/
theorem HorizonLaws.future_factor (h : HorizonLaws P G) (hab : a < b)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    P {ω | leftIncrement (G ω a) (G ω b) ∈ B ∧ onsetMark (rightIncrement (G ω a) (G ω b)) ∈ A} =
      P {ω | leftIncrement (G ω a) (G ω b) ∈ B} * restartLaw (2*(b-a)) A := by
  have hl := h.gapPair_law a (sub_pos.mpr hab)
  rw [show a+(b-a) = b by ring] at hl
  have he (S : Set WienerPair) (hs : MeasurableSet S) :
      P ((fun ω => gapPair (G ω a) (G ω b)) ⁻¹' S) =
        doubleWiener (splitDriver (b-a) ⁻¹' S) := by
    rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable hs,hl.map_eq,
      Measure.map_apply (measurable_splitDriver _) hs]
  have hb : MeasurableSet {p : WienerPair | p.1 ∈ B} := measurable_fst hB
  have hc : MeasurableSet {p : WienerPair | onsetMark p.2 ∈ A} :=
    (onsetMark_measurable.comp measurable_snd) hA
  have hp := past_restart_factor (sub_pos.mpr hab) (pastIncrement_measurable (b-a) hB) hA
  exact (he _ (hb.inter hc)).trans (hp.trans
    (congrArg (· * restartLaw (2*(b-a)) A) (he _ hb).symm))

theorem left_reverse_eq (p q : PinnedPath) :
    leftIncrement (reversePath q) (reversePath p) = rightIncrement p q := by
  ext t
  change q (-(-(t:ℝ))) - p (-(-(t:ℝ))) = q t - p t
  rw [neg_neg]

theorem HorizonLaws.past_factor (h : HorizonLaws P G) (hab : a < b)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | rightIncrement (G ω a) (G ω b) ∈ A ∧ onsetMark (leftIncrement (G ω a) (G ω b)) ∈ B} =
      P {ω | rightIncrement (G ω a) (G ω b) ∈ A} * restartLaw (2*(b-a)) B := by
  have hh := h.reflect.future_factor (neg_lt_neg hab) hA hB
  rw [show -a - -b = b-a by ring] at hh
  simp only [neg_neg,left_reverse_eq] at hh
  exact hh

end StationaryHorizon
