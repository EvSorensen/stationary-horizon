import StationaryHorizon.PositiveOnset

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

/-- The onset is positive and finite, and the process recentered at
the onset has a constant conditional law given the onset. -/
def RestartAtOnset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → WienerPath) (α : ℝ) : Prop :=
  (∀ᵐ ω ∂P, (PositiveTimes (Y ω)).Nonempty ∧ 0 < onset (Y ω)) ∧
  ∀ ⦃B : Set ℝ≥0⦄, MeasurableSet B → ∀ ⦃E : Set WienerPath⦄, MeasurableSet E →
    P {ω | onset (Y ω) ∈ B ∧ onsetMark (Y ω) ∈ E} =
      P {ω | onset (Y ω) ∈ B} * restartLaw α E

theorem delayed_restart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → WienerPath} {W : Ω → ℝ} {α : ℝ}
    (hx : HasLaw X (driverLaw α) P) (hw : ∀ᵐ ω ∂P, W ω < 0)
    (hi : IndepFun W X P) (hm : Measurable W) (hα : 0 ≤ α) :
    RestartAtOnset P (fun ω => delayedRecord (X ω) (-W ω)) α := by
  have hs := positive_after_onset hx hw hi hm hα
  have hr := reaches_of_nonneg (W := W) hx hα
  refine ⟨hs.mono fun _ h => ⟨h.2.1,h.2.2.1⟩,?_⟩
  intro B hb E he
  refine Eq.trans (measure_congr ?_) ((restart_at_passage hx hw hi hm hb he).trans
    (congrArg (· * restartLaw α E) (measure_congr ?_)))
  · filter_upwards [hs,hr] with ω h hh
    simp only [h.1,h.2.2.2,hh,true_and]
  · filter_upwards [hs,hr] with ω h hh
    simp only [h.1,hh,true_and]

theorem RestartAtOnset.transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → WienerPath} {Y : Ω' → WienerPath} {α : ℝ}
    (h : RestartAtOnset P X α) (hm : Measurable X) (hy : HasLaw Y (P.map X) Q) :
    RestartAtOnset Q Y α := by
  have ht (S : Set WienerPath) (hs : MeasurableSet S) : Q (Y ⁻¹' S) = P (X ⁻¹' S) := by
    rw [← Measure.map_apply_of_aemeasurable hy.aemeasurable hs,hy.map_eq,
      Measure.map_apply hm hs]
  constructor
  · apply ae_of_ae_map hy.aemeasurable
      (p := fun w => (PositiveTimes w).Nonempty ∧ 0 < onset w)
    rw [hy.map_eq]
    have hs : MeasurableSet {w | (PositiveTimes w).Nonempty} := by
      simpa only [mem_univ,true_and,Set.Nonempty] using (open_positiveTimes univ).measurableSet
    exact (ae_map_iff hm.aemeasurable (hs.inter (onset_measurable measurableSet_Ioi))).mpr h.1
  · intro B hb E he
    exact (ht _ ((onset_measurable hb).inter (onsetMark_measurable he))).trans
      ((h.2 hb he).trans (congrArg (· * restartLaw α E) (ht _ (onset_measurable hb)).symm))

end StationaryHorizon
