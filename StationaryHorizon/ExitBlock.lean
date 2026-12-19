import StationaryHorizon.KilledMean
import StationaryHorizon.Halves

open MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def unitScale (t : ℝ≥0) (w : WienerPath) : WienerPath :=
  ⟨fun s => (√(t:ℝ))⁻¹ * w (t*s),by fun_prop⟩

theorem unitScale_preserves {t : ℝ≥0} (ht : 0 < t) :
    MeasurePreserving (unitScale t) wiener wiener := by
  apply wiener_of_brownian
  · exact ContinuousMap.measurable_iff_eval.mpr fun s =>
      measurable_const.mul (ContinuousMap.measurable_eval (t*s))
  exact DL.standardWienerPathLaw_isBrownian.smul ht.ne'

theorem wiener_upper_tail (b : ℝ) : wiener {w : WienerPath | b < w 1} ≠ 0 := by
  have h : wiener {w : WienerPath | b < w 1} = gaussianReal 0 1 (Ioi b) :=
    (DL.standardWienerPathLaw_isBrownian.hasLaw_eval 1).measure_eq
      (p := fun x => b < x) measurableSet_Ioi
  rw [h]
  intro he
  have hv : volume (Ioi b) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
  exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne' hv

theorem survives_pos {a : ℝ} (ha : 0 < a) (t : ℝ≥0) : wiener (survives t a) ≠ 0 := by
  intro h
  have hm := killed_mean t ha
  rw [Measure.restrict_eq_zero.mpr h,integral_zero_measure] at hm
  exact ha.ne hm

/-- A positive mass of increments keeps the first coordinate below its
barrier while pushing the second beyond the side of the wedge. -/
def exitBlock (ε c C : ℝ) : Set (WienerPath × WienerPath) :=
  {q | q.1 ∈ survives 1 (ε/2) ∧ c * (2*C - q.1 1) < q.2 1}

theorem measurable_exitBlock (ε c C : ℝ) : MeasurableSet (exitBlock ε c C) :=
  (measurable_fst (survives_open _ _).measurableSet).inter (measurableSet_lt
    (measurable_const.mul (measurable_const.sub
      ((ContinuousMap.measurable_eval 1).comp measurable_fst)))
    ((ContinuousMap.measurable_eval 1).comp measurable_snd))

theorem exitBlock_pos {ε : ℝ} (he : 0 < ε) (c C : ℝ) :
    0 < (wiener.prod wiener).real (exitBlock ε c C) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hn : ∀ᵐ q ∂wiener.prod wiener, q ∉ exitBlock ε c C := by
    simpa [ae_iff] using h
  have hi := Measure.ae_ae_of_ae_prod hn
  apply survives_pos (half_pos he) 1
  suffices ∀ᵐ w ∂wiener, w ∉ survives 1 (ε/2) by
    simpa [ae_iff] using this
  filter_upwards [hi] with w hw
  intro hs
  apply wiener_upper_tail (c * (2*C - w 1))
  have hh : ∀ᵐ v ∂wiener, ¬ c * (2*C - w 1) < v 1 :=
    hw.mono fun _ hv hlt => hv ⟨hs,hlt⟩
  simpa only [ae_iff,not_not] using hh

end
end StationaryHorizon
