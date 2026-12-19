import StationaryHorizon.NegativeMaximum
import StationaryHorizon.KilledDistance

open MeasureTheory Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- The normalization used for the restart laws in Section 8. -/
def driftDriver (α : ℝ) (w : WienerPath) : WienerPath :=
  ⟨fun t => 2*w t + α*(t:ℝ),by fun_prop⟩

theorem measurable_driftDriver (α : ℝ) : Measurable (driftDriver α) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_const.mul (ContinuousMap.measurable_eval t)).add measurable_const

/-- With W = −4 and drift −2, even the event of never getting
above −2 has positive probability. The hitting time in Lemma 8.4
therefore need not be finite without a drift hypothesis. -/
theorem negative_drift_no_hit :
    0 < wiener.real {w | ∀ t : ℝ≥0, -4 + driftDriver (-2) w t < 0} := by
  have hm := wiener_negative_drift (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1)
  have hp : 0 < 1 - exp (-(2*1)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  rw [← hm] at hp
  apply hp.trans_le
  refine measureReal_mono ?_
  intro w hw t
  change -4 + (2*w t + -2*(t:ℝ)) < 0
  linarith only [hw t]

end
end StationaryHorizon
