import PathLaws.LastPassage.BrownianReversedIncrements
import Mathlib.Probability.Independence.Basic

open PathLaws MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StationaryHorizon

noncomputable section

local notation "Path" => C(ℝ, ℝ)

/-- Replace increments to the right of a cut, pinning again at zero. -/
def stitchRow (a : ℝ) (u v : Path) : Path :=
  ⟨fun x => (u (min x a) - u (min 0 a)) + (v (max x a) - v (max 0 a)), by fun_prop⟩

theorem stitchRow_left {a x y : ℝ} (u v : Path) (hx : x ≤ a) (hy : y ≤ a) :
    stitchRow a u v y - stitchRow a u v x = u y - u x := by
  simp only [stitchRow, ContinuousMap.coe_mk, min_eq_left hx, min_eq_left hy,
    max_eq_right hx, max_eq_right hy]
  ring

theorem stitchRow_right {a x y : ℝ} (u v : Path) (hx : a ≤ x) (hy : a ≤ y) :
    stitchRow a u v y - stitchRow a u v x = v y - v x := by
  simp only [stitchRow, ContinuousMap.coe_mk, min_eq_right hx, min_eq_right hy,
    max_eq_left hx, max_eq_left hy]
  ring

theorem measurable_stitchRow (a : ℝ) :
    Measurable (fun p : Path × Path => stitchRow a p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  simp only [stitchRow, ContinuousMap.coe_mk]
  fun_prop

private theorem rowPieces_indep {μ : Measure Path} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) (a : ℝ) :
    IndepFun (fun w => stitchRow a w 0) (fun w => stitchRow a 0 w) μ := by
  let left : C(ℝ≥0, ℝ) → Path := fun w =>
    ⟨fun t => w a.toNNReal - w (a-t).toNNReal, by fun_prop⟩
  let right : C(ℝ≥0, ℝ) → Path := fun w =>
    ⟨fun t => w (t-a).toNNReal - w (-a).toNNReal, by fun_prop⟩
  have ml : Measurable left := ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have mr : Measurable right := ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have he (t : ℝ) : a - ((a-t).toNNReal : ℝ) = min t a := by
    change a - max (a-t) 0 = _
    rcases le_total t a with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hf (t : ℝ) : ((t-a).toNNReal : ℝ) + a = max t a := by
    change max (t-a) 0 + a = _
    rcases le_total t a with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  have h0 := he 0
  have h1 := hf 0
  rw [sub_zero] at h0
  rw [zero_sub] at h1
  have hl : left ∘ reversedIncrementHalfPath a = fun w => stitchRow a w 0 := by
    funext w
    ext x
    simp only [Function.comp_apply,left,reversedIncrementHalfPath,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,reversedIncrementPath_apply,he,h0,stitchRow,ContinuousMap.zero_apply]
    ring
  have hr : right ∘ forwardIncrementHalfPath a = fun w => stitchRow a 0 w := by
    funext w
    ext x
    simp only [Function.comp_apply,right,forwardIncrementHalfPath,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,reanchorPath,hf,h1,stitchRow,ContinuousMap.zero_apply]
    ring
  rw [← hl,← hr]
  exact (hb.independent_increment_half_paths a).2.2.symm.comp ml mr

theorem stitchRow_preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Path} [IsProbabilityMeasure μ] (hb : IsTwoSidedBrownianReal id μ)
    (a : ℝ) {U V : Ω → Path} (hu : MeasurePreserving U P μ)
    (hv : MeasurePreserving V P μ) (hi : IndepFun U V P) :
    MeasurePreserving (fun ω => stitchRow a (U ω) (V ω)) P μ := by
  let L := fun w => stitchRow a w 0
  let R := fun w => stitchRow a 0 w
  have hl : Measurable L := (measurable_stitchRow a).comp (measurable_id.prodMk measurable_const)
  have hr : Measurable R := (measurable_stitchRow a).comp (measurable_const.prodMk measurable_id)
  have he : IdentDistrib (fun ω => (L (U ω),R (V ω))) (fun w => (L w,R w)) P μ := by
    refine ⟨((hl.comp hu.measurable).prodMk (hr.comp hv.measurable)).aemeasurable,
      (hl.prodMk hr).aemeasurable,?_⟩
    change P.map (fun ω => ((L ∘ U) ω,(R ∘ V) ω)) = μ.map (fun w => (L w,R w))
    have hpieces : IndepFun L R μ := rowPieces_indep hb a
    rw [(hi.comp hl hr).map_prod_eq_prod_map_map (hl.comp hu.measurable).aemeasurable
      (hr.comp hv.measurable).aemeasurable,
      hpieces.map_prod_eq_prod_map_map hl.aemeasurable hr.aemeasurable,
      ← Measure.map_map hl hu.measurable, ← Measure.map_map hr hv.measurable,
      hu.map_eq,hv.map_eq]
  have hadd (u v : Path) : L u + R v = stitchRow a u v := by
    ext x
    simp [L,R,stitchRow]
  have h := (he.comp (show Measurable (fun p : Path × Path => p.1 + p.2) by fun_prop)).map_eq
  simp only [Function.comp_def,hadd] at h
  refine ⟨(measurable_stitchRow a).comp (hu.measurable.prodMk hv.measurable),h.trans ?_⟩
  have hz : (fun w => stitchRow a w w) =ᵐ[μ] id := by
    filter_upwards [hb.aemeasurable_and_zero_provider.2] with w hw
    ext x
    change w 0 = 0 at hw
    have hh (t : ℝ) : w (min t a) + w (max t a) = w t + w a := by
      rcases le_total t a with h | h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,add_comm]
    simp only [stitchRow, ContinuousMap.coe_mk,id]
    linarith only [hh 0,hh x,hw]
  exact (Measure.map_congr hz).trans Measure.map_id

end
end StationaryHorizon
