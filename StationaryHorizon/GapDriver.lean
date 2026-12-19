import StationaryHorizon.HorizonGap
import StationaryHorizon.DelayedRecord
import StationaryHorizon.ExitBlock
import StationaryHorizon.WedgeMass

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def rightIncrement (p q : PinnedPath) : WienerPath :=
  ⟨fun t => q t - p t, (q.val.continuous.comp NNReal.continuous_coe).sub
    (p.val.continuous.comp NNReal.continuous_coe)⟩

theorem rightIncrement_measurable : Measurable (Function.uncurry rightIncrement) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hm := (ContinuousMap.measurable_eval (t:ℝ)).comp
    (show Measurable (Subtype.val : PinnedPath → C(ℝ,ℝ)) from measurable_subtype_coe)
  exact (hm.comp measurable_snd).sub (hm.comp measurable_fst)

def independentGap (ξ : ℝ) (p : WienerPair) : WienerPath :=
  delayedRecord (driftDriver (2*ξ) (unitScale 4 p.2)) (maximumPast ξ p.1)

theorem measurable_independentGap (ξ : ℝ) : Measurable (independentGap ξ) :=
  measurable_delayedRecord.comp (((measurable_driftDriver _).comp
    ((unitScale_preserves (by norm_num : (0:ℝ≥0) < 4)).measurable.comp measurable_snd)).prodMk
      ((measurable_maximumPast _).comp measurable_fst))

theorem future_driver (a ξ : ℝ) (p : Fin 2 → PinnedPath) (t : ℝ≥0) :
    driftDriver (2*ξ) (unitScale 4 (inputHalves a ξ p).2) t = inputDiff p t := by
  have he (u : ℝ≥0) : (inputHalves a ξ p).2 u + ξ/2*(u:ℝ) = inputDiff p (u/4) := by
    simp only [inputHalves,pathDiff,brownianDifferencePath_apply]
    exact quarter_diff a ξ p u
  have hh := he (4*t)
  rw [NNReal.coe_mul,show ((4:ℝ≥0):ℝ) = 4 by norm_num,
    show 4*(t:ℝ)/4 = t by ring] at hh
  change 2*((√((4:ℝ≥0):ℝ))⁻¹*(inputHalves a ξ p).2 (4*t)) + 2*ξ*(t:ℝ) = _
  rw [show ((4:ℝ≥0):ℝ) = 4 by norm_num,show √4 = 2 by norm_num,← hh]
  ring

theorem future_record (a ξ : ℝ) (p : Fin 2 → PinnedPath) (t : ℝ≥0) :
    recordValue (driftDriver (2*ξ) (unitScale 4 (inputHalves a ξ p).2)) t =
      windowMax (inputDiff p) t := by
  unfold recordValue windowMax
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,⟨u.2,NNReal.coe_le_coe.mpr hu⟩,(future_driver a ξ p u).symm⟩
  rintro ⟨u,hu,rfl⟩
  let v : ℝ≥0 := ⟨u,hu.1⟩
  exact ⟨v,show v ≤ t from hu.2,future_driver a ξ p v⟩

end
end StationaryHorizon
