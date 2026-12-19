import StationaryHorizon.FirstPassage

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- The positive part of the running maximum when starting at −a. -/
def delayedRecord (w : WienerPath) (a : ℝ) : WienerPath :=
  ⟨fun t => max (recordPath w t - a) 0, by fun_prop⟩

theorem measurable_delayedRecord : Measurable (Function.uncurry delayedRecord) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval t).comp
    (recordPath_measurable.comp measurable_fst)).sub measurable_snd).max measurable_const

variable {w : WienerPath} {a : ℝ} {s t : ℝ≥0}

theorem record_before (h : Reaches w a) (hw : w 0 < a) (ht : t ≤ barrierTime w a) :
    w t ≤ a := by
  rcases ht.eq_or_lt with e|e
  · rw [e,h.eq_passage hw]
  exact le_of_not_ge fun he => e.not_ge (passage_le he)

theorem delayedRecord_zero (h : Reaches w a) (hw : w 0 < a) (ht : t ≤ barrierTime w a) :
    delayedRecord w a t = 0 :=
  max_eq_right (sub_nonpos.mpr ((recordValue_le w t a).mpr fun _ hu =>
    record_before h hw (hu.trans ht)))

theorem delayedRecord_after (h : Reaches w a) (hw : w 0 < a) (u : ℝ≥0) :
    delayedRecord w a (barrierTime w a + u) =
      recordPath (brownianIncrementPath (barrierTime w a) w) u := by
  let t := barrierTime w a
  have he : w t = a := h.eq_passage hw
  let v := brownianIncrementPath t w
  have hv (s : ℝ≥0) : v s = w (t+s) - a := by
    change w (t+s) - w t = _
    rw [he]
  have hz : 0 ≤ recordValue v u := by
    have hp := le_recordValue v (show 0 ≤ u from zero_le)
    rwa [hv,add_zero,he,sub_self] at hp
  change max (recordValue w (t+u) - a) 0 = recordValue v u
  refine le_antisymm (max_le (sub_le_iff_le_add.mpr ?_) hz)
    ((recordValue_le v u _).mpr ?_)
  · apply (recordValue_le _ _ _).mpr
    intro s hs
    rcases le_total s t with hl|hl
    · exact (record_before h hw hl).trans (le_add_of_nonneg_left hz)
    have hh := le_recordValue v (show s-t ≤ u from tsub_le_iff_right.mpr (by rwa [add_comm]))
    rw [hv,add_tsub_cancel_of_le hl] at hh
    exact sub_le_iff_le_add.mp hh
  · intro s hs
    rw [hv]
    exact (sub_le_sub (le_recordValue w (add_le_add_right hs t)) (le_refl a)).trans
      (le_max_left _ _)

theorem drive_shift (α : ℝ) (t : ℝ≥0) (w : WienerPath) :
    brownianIncrementPath t (driftDriver α w) = driftDriver α (brownianIncrementPath t w) := by
  ext u
  change (2*w (t+u) + α*((t+u:ℝ≥0):ℝ)) - (2*w t + α*(t:ℝ)) =
    2*(w (t+u) - w t) + α*(u:ℝ)
  rw [NNReal.coe_add]
  ring

end
end StationaryHorizon
