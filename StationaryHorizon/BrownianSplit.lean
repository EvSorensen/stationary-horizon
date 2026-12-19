import PathLaws.LastPassage.BrownianReversedIncrements
import Mathlib.Probability.Independence.Basic

open PathLaws MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def beforeCut (a : ℝ) (w : ℝ → ℝ) (x : ℝ) := w (min x a) - w a

def afterCut (b : ℝ) (w : ℝ → ℝ) (x : ℝ) := w (max x b) - w b

theorem before_measurable (a : ℝ) : Measurable (beforeCut a) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem after_measurable (a : ℝ) : Measurable (afterCut a) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)} {a b : ℝ}

theorem brownian_cut (h : IsTwoSidedBrownianReal B P) (a : ℝ) :
    IndepFun (fun ω => beforeCut a (B ω)) (fun ω => afterCut a (B ω)) P := by
  let L := fun (w : C(ℝ≥0,ℝ)) (x : ℝ) => -w (a-x).toNNReal
  let R := fun (w : C(ℝ≥0,ℝ)) (x : ℝ) => w (x-a).toNNReal
  have ml : Measurable L := Measurable.of_eval fun _ => (ContinuousMap.measurable_eval _).neg
  have mr : Measurable R := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  refine ((h.independent_increment_half_paths a).2.2.symm.comp ml mr).congr ?_ ?_
  · exact .of_forall fun ω => funext fun x => by
      simp only [Function.comp_apply,L,reversedIncrementHalfPath_apply,beforeCut]
      rw [show a-((a-x).toNNReal:ℝ) = min x a by
        change a-max (a-x) 0 = _
        rcases le_total x a with hx|hx
        · rw [min_eq_left hx,max_eq_left (sub_nonneg.mpr hx)]; ring
        · rw [min_eq_right hx,max_eq_right (sub_nonpos.mpr hx)]; ring]
      ring
  · exact .of_forall fun ω => funext fun x => by
      simp only [Function.comp_apply,R,forwardIncrementHalfPath_apply,afterCut]
      rw [show a+((x-a).toNNReal:ℝ) = max x a by
        change a+max (x-a) 0 = _
        rcases le_total x a with hx|hx
        · rw [max_eq_right hx,max_eq_right (sub_nonpos.mpr hx)]; ring
        · rw [max_eq_left hx,max_eq_left (sub_nonneg.mpr hx)]; ring]

theorem brownian_split (h : IsTwoSidedBrownianReal B P) (hab : a < b) :
    let U := fun ω => beforeCut a (B ω)
    let V := fun ω => afterCut b (B ω)
    let Z := fun ω => B ω b - B ω a
    IndepFun U (fun ω => (V ω,Z ω)) P ∧ IndepFun V Z P ∧ NullSingletonClass (P.map Z) := by
  intro U V Z
  refine ⟨?_,?_,?_⟩
  · refine ((brownian_cut h a).comp measurable_id
      ((after_measurable b).prodMk (measurable_pi_apply b))).congr Filter.EventuallyEq.rfl ?_
    apply Filter.Eventually.of_forall
    intro ω
    apply Prod.ext
    · funext x
      simp only [Function.comp_apply,V,afterCut,max_eq_left hab.le,
        max_eq_left (hab.le.trans (le_max_right x b)),sub_sub_sub_cancel_right]
    · simp only [Function.comp_apply,Z,afterCut,max_eq_left hab.le]
  · refine ((brownian_cut h b).symm.comp measurable_id
      (measurable_pi_apply a).neg).congr Filter.EventuallyEq.rfl ?_
    exact .of_forall fun ω => by simp [Z,beforeCut,min_eq_left hab.le]
  · let T : ℝ≥0 := ⟨b-a,sub_pos.mpr hab |>.le⟩
    have hl := (h.independent_increment_half_paths a).1.hasLaw_eval T
    have he : (fun ω => forwardIncrementHalfPath a (B ω) T) = Z := by
      funext ω
      rw [forwardIncrementHalfPath_apply, show a+(T:ℝ) = b by change a+(b-a) = b; ring]
    rw [← he,hl.map_eq]
    exact nullSingletonClass_gaussianReal (μ := 0)
      (ne_of_gt (show 0 < T from sub_pos.mpr hab))

end
end StationaryHorizon
