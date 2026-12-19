import StationaryHorizon.DriftWindow

open MeasureTheory PathLaws PathLaws.Queues Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

variable {μ ν : Fin 2 → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {d : Fin 2 → ℝ}

def driftPair (d : Fin 2 → ℝ) (r : ℝ) (s : ℝ≥0) : LinePair → WindowPath × WindowPath :=
  Prod.map (driftWindow (2*d 0) r s) (driftWindow (2*d 1) r s) ∘
    (MeasurableEquiv.piFinTwo (fun _ => PinnedPath))

set_option maxHeartbeats 700000 in
theorem BrownianInputs.window_pair (h : BrownianInputs μ d) (r : ℝ) {s : ℝ≥0} (hs : 0 < s) :
    Measure.QuasiMeasurePreserving (driftPair d r s) (Measure.pi μ) (windowLaw.prod windowLaw) := by
  have hi := MeasureTheory.QuasiMeasurePreserving.prodMap (driftWindow_law (h 0) r hs)
    (driftWindow_law (h 1) r hs)
  have hf := (measurePreserving_piFinTwo μ).quasiMeasurePreserving
  exact hi.comp hf

set_option maxHeartbeats 700000 in
theorem BrownianInputs.fixed_window (h : BrownianInputs μ d) (k : BrownianInputs ν d)
    (r : ℝ) {s : ℝ≥0} (hs : 0 < s) (j : Bool) :
    ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi ν),
      ¬ WindowRecord (readWindow r s (p.1 0)) (readWindow r s (p.1 1))
        (readWindow r s (p.2 0)) (readWindow r s (p.2 (if j then 1 else 0))) := by
  have hz : ∀ᵐ p ∂quadLaw windowLaw, p ∉ segmentRecord j :=
    ae_iff.mpr (by simpa using segmentRecord_null j)
  have hp := MeasureTheory.QuasiMeasurePreserving.prodMap (h.window_pair r hs) (k.window_pair r hs)
  have hq : 0 < windowFactor s := by unfold windowFactor; positivity
  filter_upwards [hp.ae hz] with p he
  intro hw
  apply he
  have hh := (sameWindow_record hq (driftWindow_same (2*d 0) r s (p.1 0))
    (driftWindow_same (2*d 1) r s (p.1 1)) (driftWindow_same (2*d 0) r s (p.2 0))
    (driftWindow_same (2*d (if j then 1 else 0)) r s (p.2 (if j then 1 else 0)))).mpr hw
  cases j <;> exact hh

end
end StationaryHorizon
