import StationaryHorizon.PositiveRecord
import StationaryHorizon.RestartLaw
import StationaryHorizon.Onset

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → WienerPath} {W : Ω → ℝ} {α : ℝ}

theorem onset_eq_passage {w : WienerPath} {a : ℝ} (hh : Reaches w a) (hw : w 0 < a)
    (hp : ∀ t > (0:ℝ≥0), 0 < passageMark (a,w) t) :
    onset (delayedRecord w a) = barrierTime w a ∧ (PositiveTimes (delayedRecord w a)).Nonempty := by
  apply onset_characterization (fun _ ht => delayedRecord_zero hh hw ht)
  intro s hs
  have h := hp (s-barrierTime w a) (tsub_pos_of_lt hs)
  change 0 < delayedRecord w a (barrierTime w a + (s-barrierTime w a)) -
    delayedRecord w a (barrierTime w a) at h
  rwa [add_tsub_cancel_of_le hs.le,delayedRecord_zero hh hw le_rfl,sub_zero] at h

theorem positive_after_onset (hx : HasLaw X (driverLaw α) P) (hw : ∀ᵐ ω ∂P, W ω < 0)
    (hi : IndepFun W X P) (hm : Measurable W) (hα : 0 ≤ α) :
    ∀ᵐ ω ∂P,
      let w := delayedRecord (X ω) (-W ω)
      onset w = barrierTime (X ω) (-W ω) ∧ (PositiveTimes w).Nonempty ∧ 0 < onset w ∧
      onsetMark w = passageMark (-W ω,X ω) := by
  have hr := restart_nonnegative hx hw hi hm hα
  have hp : ∀ᵐ ω ∂P, ∀ t > (0:ℝ≥0), 0 < passageMark (-W ω,X ω) t := by
    apply ae_of_ae_map hr.aemeasurable (p := fun p => ∀ t > (0:ℝ≥0), 0 < p t)
    rw [hr.map_eq]
    exact restartLaw_positive α
  have hz : ∀ᵐ ω ∂P, X ω 0 = 0 := by
    apply ae_of_ae_map hx.aemeasurable (p := fun w => w 0 = 0)
    rw [hx.map_eq]
    apply (ae_map_iff (measurable_driftDriver α).aemeasurable
      ((ContinuousMap.measurable_eval 0) (measurableSet_singleton (0:ℝ)))).mpr
    filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w he
    simp [driftDriver,he]
  filter_upwards [hw,hp,hz,reaches_of_nonneg (W := W) hx hα] with ω hn hh he hreach
  have h₀ : X ω 0 < -W ω := by rw [he]; exact neg_pos.mpr hn
  obtain ⟨ht,hne⟩ := onset_eq_passage hreach h₀ hh
  exact ⟨ht,hne,ht.symm ▸ hreach.passage_pos h₀,by unfold onsetMark; rw [ht]; rfl⟩

end StationaryHorizon
