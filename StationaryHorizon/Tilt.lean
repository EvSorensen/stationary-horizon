import PathLaws.LastPassage.BrownianChamberDriftTilt
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)
local notation "Seg[" T "]" => C(Icc (0 : ℝ) (T : ℝ), ℝ)

/-- Pushing a likelihood ratio through the statistic it depends on. -/
theorem map_likelihood {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {X : Ω → E} {r : E → ℝ≥0∞} (hX : Measurable X) (hr : Measurable r) :
    (P.withDensity (fun ω => r (X ω))).map X = (P.map X).withDensity r := by
  ext s hs
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), withDensity_apply _ hs,
    setLIntegral_map hs hr hX]

def tiltWeight (T : ℝ≥0) (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a*x - a^2*(T:ℝ)/2))

theorem measurable_tiltWeight (T : ℝ≥0) (a : ℝ) : Measurable (tiltWeight T a) :=
  ((measurable_const.mul measurable_id).sub measurable_const).exp.ennreal_ofReal

def addSlope (T : ℝ≥0) (a : ℝ) (p : Seg[T]) : Seg[T] :=
  p + ⟨fun s => a*s.1, continuous_const.mul continuous_subtype_val⟩

def endTime (T : ℝ≥0) : Icc (0:ℝ) (T:ℝ) := ⟨T, T.2, le_rfl⟩

def wiener : Measure Paths := DL.standardWienerPathLaw.toMeasure

instance : IsProbabilityMeasure wiener := by unfold wiener; infer_instance

theorem measurable_chamberPath (T : ℝ≥0) : Measurable (brownianChamberPath T 0) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact measurable_const.add (ContinuousMap.measurable_eval (⟨u.1, u.2.1⟩ : ℝ≥0))

/-- The one-coordinate specialization of DOV's change of measure for
Brownian chambers, before imposing any non-intersection constraint. -/
theorem segment_tilt (T : ℝ≥0) (hT : 0 < (T:ℝ)) (a : ℝ) :
    (wiener.map (brownianChamberPath T 0)).map (addSlope T a) =
      (wiener.map (brownianChamberPath T 0)).withDensity
        (fun p => tiltWeight T a (p (endTime T))) := by
  let μ := wiener.map (brownianChamberPath T 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_chamberPath T).aemeasurable).mpr inferInstance
  let ν := fun _ : Fin 1 => μ
  let X := fun p : Fin 1 → Seg[T] => p 0
  let Y := fun p : Fin 1 → Seg[T] => fun i => addSlope T a (p i)
  let r := fun p : Seg[T] => tiltWeight T a (p (endTime T))
  have hX : Measurable X := measurable_pi_apply _
  have hY : Measurable Y := by unfold Y addSlope; fun_prop
  have hr : Measurable r := (measurable_tiltWeight T a).comp (ContinuousMap.measurable_eval _)
  have he : (Measure.pi ν).map Y = (Measure.pi ν).withDensity (fun p => r (X p)) := by
    have h := brownianChamberPathsKernel_map_drift (n := 1) T hT (fun _ => 0) (fun _ => a)
    rw [brownianChamberPathsKernel_apply] at h
    simp only [Fin.sum_univ_one, sub_zero] at h
    exact h
  have hx : (Measure.pi ν).map X = μ := (measurePreserving_eval ν 0).map_eq
  change μ.map (addSlope T a) = μ.withDensity r
  rw [← hx, Measure.map_map (by unfold addSlope; fun_prop) hX, ← map_likelihood _ hX hr, ← he,
    Measure.map_map hX hY]
  rfl

/-- An event of the path up to T under drift a is weighted by the
terminal likelihood. This applies to Borel events on continuous paths. -/
theorem drift_event (T : ℝ≥0) (hT : 0 < (T:ℝ)) (a : ℝ) {S : Set Seg[T]}
    (hs : MeasurableSet S) :
    wiener {w | addSlope T a (brownianChamberPath T 0 w) ∈ S} =
      ∫⁻ w in (brownianChamberPath T 0) ⁻¹' S, tiltWeight T a (w T) ∂wiener := by
  have hY : Measurable (addSlope T a) := by unfold addSlope; fun_prop
  have hr : Measurable (fun p : Seg[T] => tiltWeight T a (p (endTime T))) :=
    (measurable_tiltWeight T a).comp (ContinuousMap.measurable_eval _)
  have h := congrArg (fun μ : Measure Seg[T] => μ S) (segment_tilt T hT a)
  rw [Measure.map_apply hY hs, Measure.map_apply (measurable_chamberPath T) (hY hs),
    withDensity_apply _ hs, setLIntegral_map hs hr (measurable_chamberPath T)] at h
  have hend (w : Paths) : brownianChamberPath T 0 w (endTime T) = w T :=
    zero_add _
  simp only [hend] at h
  exact h

end
end StationaryHorizon
