import StationaryHorizon.ProfileScaling
import StationaryHorizon.Tilt
import PathLaws.LastPassage.BrownianDifferencePath

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)

/-- Center a variance-two input of drift 2a on the quarter-speed clock
and rescale to unit variance. -/
def quarterInput (a : ℝ) (p : PinnedPath) : C(ℝ, ℝ) :=
  (affinePath (1/4) (Real.sqrt 2) 0 (-(Real.sqrt 2*a/2)) p).val

def halves (a : ℝ) (p : PinnedPath) : Paths × Paths :=
  (⟨fun t => quarterInput a p (-(t:ℝ)), (quarterInput a p).continuous.comp
    NNReal.continuous_coe.neg⟩,
   ⟨fun t => quarterInput a p (t:ℝ), (quarterInput a p).continuous.comp NNReal.continuous_coe⟩)

theorem measurable_halves (a : ℝ) : Measurable (halves a) := by
  have hm : Measurable (quarterInput a) :=
    measurable_subtype_coe.comp (measurable_affinePath _ _ _ _)
  apply Measurable.prodMk
  · apply ContinuousMap.measurable_iff_eval.mpr
    exact fun u => (ContinuousMap.measurable_eval (-(u:ℝ))).comp hm
  · apply ContinuousMap.measurable_iff_eval.mpr
    exact fun u => (ContinuousMap.measurable_eval (u:ℝ)).comp hm

theorem quarterInput_brownian {μ : Measure PinnedPath} {a : ℝ}
    (hb : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*a)) :
    IsTwoSidedBrownianReal (quarterInput a) μ := by
  have hh := affine_brownian (B := id) (by norm_num : (0:ℝ) < 1/4)
    (by positivity : 0 < Real.sqrt 2) 0 (-(Real.sqrt 2*a/2)) hb
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show (2:ℝ)*(1/4)*2 = 1 by norm_num,
    show Real.sqrt 2*(1/4)*(2*a)+ -(Real.sqrt 2*a/2) = 0 by ring] at hh
  refine hh.2.congr_paths (.of_forall fun p => ?_)
  ext x
  change (Real.sqrt 1)⁻¹ * (quarterInput a p x - 0*x) = quarterInput a p x
  simp

theorem wiener_of_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Paths} (hm : Measurable X)
    (hb : IsBrownianReal (fun t ω => X ω t) P) : MeasurePreserving X P wiener := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp : IsBrownianReal (fun t (w : Paths) => w t) (P.map X) := by
    refine ⟨⟨fun I => ?_⟩, .of_forall fun w => w.continuous⟩
    have he : Measurable (fun w : Paths => I.restrict (fun t => w t)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval _
    refine ⟨he.aemeasurable, ?_⟩
    rw [Measure.map_map he hm]
    exact (hb.hasLaw I).map_eq
  exact ⟨hm, congrArg ProbabilityMeasure.toMeasure
    (existsUnique_isBrownianReal_eval.unique
      (show IsBrownianReal (fun t (w : Paths) => w t)
        (↑(⟨P.map X, inferInstance⟩ : ProbabilityMeasure Paths) : Measure Paths) from hp)
      DL.standardWienerPathLaw_isBrownian)⟩

theorem halves_law {μ : Measure PinnedPath} [IsProbabilityMeasure μ] {a : ℝ}
    (hb : is_two_sided_brownian_with_drift Subtype.val μ 2 (2*a)) :
    MeasurePreserving (halves a) μ (wiener.prod wiener) := by
  obtain ⟨hp,hn,hi⟩ := quarterInput_brownian hb
  have hm := measurable_halves a
  have h₁ := wiener_of_brownian hm.fst hn
  have h₂ := wiener_of_brownian hm.snd hp
  have hind : IndepFun (fun p => (halves a p).1) (fun p => (halves a p).2) μ := by
    have he := hi.symm
    unfold IndepFun Kernel.IndepFun at he ⊢
    simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
      Function.comp_def] at he ⊢
    exact he
  refine ⟨hm, ?_⟩
  exact (hind.map_prod_eq_prod_map_map hm.fst.aemeasurable hm.snd.aemeasurable).trans
    (congrArg₂ Measure.prod h₁.map_eq h₂.map_eq)

end
end StationaryHorizon
