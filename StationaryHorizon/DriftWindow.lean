import StationaryHorizon.StandardWindow
import StationaryHorizon.BrownianInputs

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def centeredLine (m : ℝ) (p : PinnedPath) : C(ℝ,ℝ) :=
  (√2)⁻¹ • (p.val - linearDriftPath m)

def centeredWindow (m r : ℝ) (s : ℝ≥0) (p : PinnedPath) : WindowPath :=
  brownianChamberPath 3 0 (unitScale s (forwardIncrementHalfPath r (centeredLine m p)))

def windowFactor (s : ℝ≥0) : ℝ := (√(s:ℝ))⁻¹ * (√2)⁻¹

def driftWindow (m r : ℝ) (s : ℝ≥0) (p : PinnedPath) : WindowPath :=
  addSlope 3 (windowFactor s * m * s) (centeredWindow m r s p)

def readWindow (r : ℝ) (s : ℝ≥0) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun x => p (r + (s:ℝ)*x)

theorem driftWindow_same (m r : ℝ) (s : ℝ≥0) (p : PinnedPath) :
    SameWindow (windowFactor s) (readWindow r s p) (windowValue (driftWindow m r s p)) := by
  intro t ht
  let u : ℝ≥0 := ⟨t,ht.1⟩
  rw [windowValue_apply _ ht]
  change (0 + (√(s:ℝ))⁻¹ * forwardIncrementHalfPath r (centeredLine m p)
    (s * u)) + windowFactor s * m * (s:ℝ)*t = _
  rw [forwardIncrementHalfPath_apply,NNReal.coe_mul]
  change (0 + (√(s:ℝ))⁻¹ * ((√2)⁻¹ * (p (r+(s:ℝ)*t) - m*(r+(s:ℝ)*t)) -
    (√2)⁻¹ * (p r - m*r))) + windowFactor s * m * (s:ℝ)*t =
    windowFactor s * (p (r+(s:ℝ)*t) - p (r+(s:ℝ)*0))
  rw [mul_zero,add_zero]
  unfold windowFactor
  ring

variable {μ : Measure PinnedPath} [IsProbabilityMeasure μ] {m : ℝ} {s : ℝ≥0}

theorem centeredWindow_law (hb : is_two_sided_brownian_with_drift Subtype.val μ 2 m)
    (r : ℝ) (hs : 0 < s) : MeasurePreserving (centeredWindow m r s) μ windowLaw := by
  have hx : IsTwoSidedBrownianReal (centeredLine m) μ := hb.2
  have hm : Measurable (centeredLine m) := by
    unfold centeredLine
    fun_prop
  have hp : MeasurePreserving (fun p => forwardIncrementHalfPath r (centeredLine m p))
      μ wiener := by
    refine wiener_of_brownian ?_ (hx.independent_increment_half_paths r).1
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [forwardIncrementHalfPath_apply]
    exact ((ContinuousMap.measurable_eval _).comp hm).sub ((ContinuousMap.measurable_eval _).comp hm)
  exact (show MeasurePreserving (brownianChamberPath 3 0) wiener windowLaw from
    ⟨measurable_chamberPath 3,rfl⟩).comp ((unitScale_preserves hs).comp hp)

theorem driftWindow_law (hb : is_two_sided_brownian_with_drift Subtype.val μ 2 m)
    (r : ℝ) (hs : 0 < s) : Measure.QuasiMeasurePreserving (driftWindow m r s) μ windowLaw := by
  have hm : Measurable (addSlope 3 (windowFactor s * m * s)) := by unfold addSlope; fun_prop
  have hp := centeredWindow_law hb r hs
  have hq : Measure.QuasiMeasurePreserving (addSlope 3 (windowFactor s * m * s))
      (wiener.map (brownianChamberPath 3 0)) (wiener.map (brownianChamberPath 3 0)) := by
    refine ⟨hm,?_⟩
    rw [segment_tilt 3 (by norm_num)]
    exact withDensity_absolutelyContinuous _ _
  exact hq.comp hp.quasiMeasurePreserving

end
end StationaryHorizon
