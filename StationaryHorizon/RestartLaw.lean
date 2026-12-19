import StationaryHorizon.DriverReaches
import StationaryHorizon.PassageFactor

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → WienerPath} {W : Ω → ℝ} {α : ℝ}

omit [IsProbabilityMeasure P] in
theorem reaches_of_nonneg (hx : HasLaw X (driverLaw α) P) (hα : 0 ≤ α) :
    ∀ᵐ ω ∂P, Reaches (X ω) (-W ω) := by
  have h : ∀ᵐ ω ∂P, ∀ a : ℝ, Reaches (X ω) a := by
    apply ae_of_ae_map hx.aemeasurable (p := fun w => ∀ a, Reaches w a)
    rw [hx.map_eq]
    exact driver_reaches hα
  exact h.mono fun ω hw => hw (-W ω)

/-- Lemma 8.4, equation (8.10), for any drift with almost sure passage.
The nonnegative case includes all dyadic applications in Corollary 8.5. -/
theorem restart_unconditional (hx : HasLaw X (driverLaw α) P) (hw : ∀ᵐ ω ∂P, W ω < 0)
    (hi : IndepFun W X P) (hm : Measurable W)
    (hh : ∀ᵐ ω ∂P, Reaches (X ω) (-W ω)) :
    HasLaw (fun ω => passageMark (-W ω,X ω)) (restartLaw α) P := by
  have hz : AEMeasurable (fun ω => passageMark (-W ω,X ω)) P :=
    passageMark_measurable.comp_aemeasurable (hm.neg.aemeasurable.prodMk hx.aemeasurable)
  refine ⟨hz,?_⟩
  ext E he
  rw [Measure.map_apply_of_aemeasurable hz he]
  have h := restart_at_passage hx hw hi hm MeasurableSet.univ he
  have hf : P {ω | Reaches (X ω) (-W ω) ∧ barrierTime (X ω) (-W ω) ∈ univ} = 1 :=
    by
      refine Eq.trans (measure_congr (t := univ) ?_) measure_univ
      filter_upwards [hh] with ω hp
      simp [hp]
  rw [hf,one_mul] at h
  refine Eq.trans (measure_congr ?_) h
  filter_upwards [hh] with ω hω
  simp [hω]

theorem restart_nonnegative (hx : HasLaw X (driverLaw α) P) (hw : ∀ᵐ ω ∂P, W ω < 0)
    (hi : IndepFun W X P) (hm : Measurable W) (hα : 0 ≤ α) :
    HasLaw (fun ω => passageMark (-W ω,X ω)) (restartLaw α) P :=
  restart_unconditional hx hw hi hm (reaches_of_nonneg hx hα)

end StationaryHorizon
