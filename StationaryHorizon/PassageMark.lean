import StationaryHorizon.FiniteFirstShift
import StationaryHorizon.DelayedRecord

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- The pair consists of the positive level −W and the Brownian path
with drift. -/
def passageTime (p : ℝ × WienerPath) := barrierTime p.2 p.1

def passageEvent (B : Set ℝ≥0) : Set (ℝ × WienerPath) :=
  {p | Reaches p.2 p.1 ∧ passageTime p ∈ B}

def passageMark (p : ℝ × WienerPath) : WienerPath :=
  brownianIncrementPath (passageTime p) (delayedRecord p.2 p.1)

theorem passageTime_measurable : Measurable passageTime :=
  measurable_passage.comp measurable_swap

theorem passageEvent_measurable {B : Set ℝ≥0} (hb : MeasurableSet B) :
    MeasurableSet (passageEvent B) :=
  (measurable_reaches.preimage measurable_swap).inter (hb.preimage passageTime_measurable)

theorem passageMark_measurable : Measurable passageMark :=
  measurable_path_shift.comp (passageTime_measurable.prodMk
    (measurable_delayedRecord.comp measurable_swap))

theorem passageMark_eq {a : ℝ} {w : WienerPath} (hh : Reaches w a) (hw : w 0 < a) :
    passageMark (a,w) = recordPath (brownianIncrementPath (barrierTime w a) w) := by
  ext t
  change delayedRecord w a (barrierTime w a + t) - delayedRecord w a (barrierTime w a) = _
  rw [delayedRecord_after hh hw,delayedRecord_zero hh hw le_rfl,sub_zero]

def driverLaw (α : ℝ) := wiener.map (driftDriver α)

instance (α : ℝ) : IsProbabilityMeasure (driverLaw α) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_driftDriver α).aemeasurable).mpr inferInstance

theorem passageMark_level (α : ℝ) {a : ℝ} (ha : 0 < a) {B : Set ℝ≥0} (hb : MeasurableSet B)
    {E : Set WienerPath} (he : MeasurableSet E) :
    driverLaw α (Prod.mk a ⁻¹' (passageEvent B ∩ passageMark ⁻¹' E)) =
      driverLaw α (Prod.mk a ⁻¹' passageEvent B) * restartLaw α E := by
  have hm : Measurable (Prod.mk a : WienerPath → ℝ × WienerPath) := measurable_const.prodMk measurable_id
  have hd := measurable_driftDriver α
  have hs := recordPath_measurable.comp hd
  have hB := passageEvent_measurable hb
  unfold driverLaw restartLaw
  rw [Measure.map_apply hd (hm (hB.inter (passageMark_measurable he))),
    Measure.map_apply hd (hm hB),Measure.map_apply hs he]
  refine Eq.trans (measure_congr ?_) (firstShift_finite α a hb (hs he))
  filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
  have h₀ : driftDriver α w 0 < a := by simpa [driftDriver,hw] using ha
  apply propext
  change ((a,driftDriver α w) ∈ passageEvent B ∧ passageMark (a,driftDriver α w) ∈ E) ↔
    ((a,driftDriver α w) ∈ passageEvent B ∧ recordPath (driftDriver α (firstShift α a w)) ∈ E)
  exact and_congr_right fun h => by rw [passageMark_eq h.1 h₀,drive_shift]; rfl

end
end StationaryHorizon
