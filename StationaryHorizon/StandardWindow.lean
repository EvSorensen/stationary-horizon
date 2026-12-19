import StationaryHorizon.SegmentRecord
import StationaryHorizon.SameWindow
import StationaryHorizon.RecordWindowNull
import StationaryHorizon.RowArray

open MeasureTheory Set PathLaws
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def windowLaw : Measure WindowPath := wiener.map (brownianChamberPath 3 0)

instance : IsProbabilityMeasure windowLaw :=
  (Measure.isProbabilityMeasure_map_iff (measurable_chamberPath 3).aemeasurable).mpr inferInstance

def standardWindow (w : C(ℝ,ℝ)) : WindowPath :=
  brownianChamberPath 3 0 (forwardIncrementHalfPath 0 w)

theorem standardWindow_law {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) : MeasurePreserving standardWindow μ windowLaw := by
  have hp : MeasurePreserving (forwardIncrementHalfPath 0) μ wiener := by
    refine wiener_of_brownian ?_ (hb.independent_increment_half_paths 0).1
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [forwardIncrementHalfPath_apply]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  exact (show MeasurePreserving (brownianChamberPath 3 0) wiener windowLaw from
    ⟨measurable_chamberPath 3,rfl⟩).comp hp

theorem windowValue_apply (p : WindowPath) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 3) :
    windowValue p t = p ⟨t,ht⟩ := by
  unfold windowValue
  congr 1
  exact Subtype.ext (by simp [projIcc,ht.1,ht.2])

theorem standardWindow_same (w : C(ℝ,ℝ)) : SameWindow 1 w (windowValue (standardWindow w)) := by
  intro t ht
  let u : ℝ≥0 := ⟨t,ht.1⟩
  rw [windowValue_apply _ ht]
  change 0 + forwardIncrementHalfPath 0 w u = _
  rw [forwardIncrementHalfPath_apply,zero_add,zero_add,one_mul]
  rfl

theorem pickLine_map {A B : Type} (f : A → B) (j : Bool) (p : A × A) :
    pickLine j (Prod.map f f p) = f (pickLine j p) := by cases j <;> rfl

theorem segmentRecord_null (j : Bool) : quadLaw windowLaw (segmentRecord j) = 0 := by
  obtain ⟨μ,hμ,hb⟩ := standard_row_exists
  rw [← (quadMap_law (standardWindow_law hb)).measure_preimage
    (segmentRecord_measurable j).nullMeasurableSet]
  refine measure_mono_null ?_ (recordWindow_null hb j)
  intro p hp
  change WindowRecord (windowValue (standardWindow p.1.1)) (windowValue (standardWindow p.1.2))
    (windowValue (standardWindow p.2.1))
    (windowValue (pickLine j (Prod.map standardWindow standardWindow p.2))) at hp
  rw [pickLine_map] at hp
  exact (sameWindow_record zero_lt_one (standardWindow_same _) (standardWindow_same _)
    (standardWindow_same _) (standardWindow_same _)).mp hp

end
end StationaryHorizon
