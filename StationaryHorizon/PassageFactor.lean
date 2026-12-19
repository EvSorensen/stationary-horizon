import StationaryHorizon.PassageMark

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → WienerPath} {W : Ω → ℝ} {α : ℝ}

theorem passageMark_product (α : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ha : ∀ᵐ a ∂μ, 0 < a) {B : Set ℝ≥0} (hb : MeasurableSet B)
    {E : Set WienerPath} (he : MeasurableSet E) :
    (μ.prod (driverLaw α)) (passageEvent B ∩ passageMark ⁻¹' E) =
      (μ.prod (driverLaw α)) (passageEvent B) * restartLaw α E := by
  have hm := passageEvent_measurable hb
  rw [Measure.prod_apply (hm.inter (passageMark_measurable he)),
    Measure.prod_apply hm,← lintegral_mul_const _ (measurable_measure_prodMk_left hm)]
  apply lintegral_congr_ae
  filter_upwards [ha] with a hw
  exact passageMark_level α hw hb he

/-- Lemma 8.4, equation (8.9) as a disintegration. The same constant
kernel works at every finite hitting time, including for negative drift. -/
theorem restart_at_passage (hx : HasLaw X (driverLaw α) P) (hw : ∀ᵐ ω ∂P, W ω < 0)
    (hi : IndepFun W X P) (hm : Measurable W) {B : Set ℝ≥0} (hb : MeasurableSet B)
    {E : Set WienerPath} (he : MeasurableSet E) :
    P {ω | Reaches (X ω) (-W ω) ∧ barrierTime (X ω) (-W ω) ∈ B ∧
        passageMark (-W ω,X ω) ∈ E} =
      P {ω | Reaches (X ω) (-W ω) ∧ barrierTime (X ω) (-W ω) ∈ B} * restartLaw α E := by
  let U := fun ω => -W ω
  let Z := fun ω => (U ω,X ω)
  have hu : Measurable U := hm.neg
  have hz : AEMeasurable Z P := hu.aemeasurable.prodMk hx.aemeasurable
  have hi' : IndepFun U X P := hi.comp measurable_neg measurable_id
  have hp : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have ha : ∀ᵐ a ∂P.map U, 0 < a := (ae_map_iff hu.aemeasurable measurableSet_Ioi).mpr
    (hw.mono fun _ h => neg_pos.mpr h)
  have hZ : P.map Z = (P.map U).prod (driverLaw α) :=
    (hi'.map_prod_eq_prod_map_map hu.aemeasurable hx.aemeasurable).trans
      (congrArg (Measure.prod (P.map U)) hx.map_eq)
  have hs := passageMark_product α ha hb he
  have hB := passageEvent_measurable hb
  rw [← hZ,Measure.map_apply_of_aemeasurable hz (hB.inter (passageMark_measurable he)),
    Measure.map_apply_of_aemeasurable hz hB] at hs
  refine Eq.trans (congrArg P ?_) hs
  ext ω
  exact and_assoc.symm

end StationaryHorizon
