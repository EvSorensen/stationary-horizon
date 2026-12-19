import StationaryHorizon.FourPaths
import StationaryHorizon.ExitBlock
import StationaryHorizon.BrownianSplit

open MeasureTheory ProbabilityTheory PathLaws Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def scaledCut (u : ℝ) (δ : ℝ≥0) (w : C(ℝ,ℝ)) : WienerPair :=
  (unitScale δ (reversedIncrementHalfPath u w),unitScale δ (forwardIncrementHalfPath u w))

theorem scaledCut_law {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) (u : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) :
    MeasurePreserving (scaledCut u δ) μ doubleWiener := by
  obtain ⟨hf,hr,hi⟩ := hb.independent_increment_half_paths u
  have h₁ : MeasurePreserving (reversedIncrementHalfPath u) μ wiener := by
    refine wiener_of_brownian ?_ hr
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [reversedIncrementHalfPath_apply]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have h₂ : MeasurePreserving (forwardIncrementHalfPath u) μ wiener := by
    refine wiener_of_brownian ?_ hf
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    simp only [forwardIncrementHalfPath_apply]
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have h : MeasurePreserving (fun w => (reversedIncrementHalfPath u w,forwardIncrementHalfPath u w))
      μ doubleWiener := ⟨h₁.measurable.prodMk h₂.measurable,
    (hi.symm.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable).trans
      (congrArg₂ Measure.prod h₁.map_eq h₂.map_eq)⟩
  exact ((unitScale_preserves hδ).prod (unitScale_preserves hδ)).comp h

abbrev FourPaths := Quad C(ℝ,ℝ)

def gridCut (u : ℝ) (δ : ℝ≥0) (p : FourPaths) :=
  splitQuad (quadMap (scaledCut u δ) p)

theorem gridCut_law {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) (u : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) :
    MeasurePreserving (gridCut u δ) (quadLaw μ) ((quadLaw wiener).prod (quadLaw wiener)) :=
  (splitQuad_law _ _).comp (quadMap_law (scaledCut_law hb u hδ))

theorem scaledCut_left (w : C(ℝ,ℝ)) (u : ℝ) (δ v : ℝ≥0) :
    (scaledCut u δ w).1 v = (√(δ:ℝ))⁻¹ * (w u - w (u - (δ:ℝ)*v)) := by
  change (√(δ:ℝ))⁻¹ * reversedIncrementHalfPath u w (δ*v) = _
  rw [reversedIncrementHalfPath_apply,NNReal.coe_mul]

theorem scaledCut_right (w : C(ℝ,ℝ)) (u : ℝ) (δ v : ℝ≥0) :
    (scaledCut u δ w).2 v = (√(δ:ℝ))⁻¹ * (w (u + (δ:ℝ)*v) - w u) := by
  change (√(δ:ℝ))⁻¹ * forwardIncrementHalfPath u w (δ*v) = _
  rw [forwardIncrementHalfPath_apply,NNReal.coe_mul]

end
end StationaryHorizon
