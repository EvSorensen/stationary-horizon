import StationaryHorizon.Halves

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues
open scoped NNReal

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)

def pathDiff (p : Paths × Paths) : Paths := brownianDifferencePath p.2 p.1

theorem wiener_eval_of_preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Paths} (h : MeasurePreserving X P wiener) :
    IsBrownianReal (fun t ω => X ω t) P := by
  refine ⟨⟨fun I => ?_⟩, .of_forall fun ω => (X ω).continuous⟩
  exact (DL.standardWienerPathLaw_isBrownian.hasLaw I).comp h.hasLaw

theorem pathDiff_law : MeasurePreserving pathDiff (wiener.prod wiener) wiener := by
  have hi : IndepFun Prod.fst Prod.snd (wiener.prod wiener) :=
    indepFun_prod measurable_id measurable_id
  apply wiener_of_brownian
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    simp only [pathDiff, brownianDifferencePath_apply]
    exact (((ContinuousMap.measurable_eval t).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval t).comp measurable_fst)).div_const _
  · exact brownianDifferencePath_isBrownianReal
      (wiener_eval_of_preserving measurePreserving_snd)
      (wiener_eval_of_preserving measurePreserving_fst) hi.symm

def inputHalves (a ξ : ℝ) (p : Fin 2 → PinnedPath) : Paths × Paths :=
  (pathDiff ((halves a (p 0)).1, (halves (a+ξ) (p 1)).1),
   pathDiff ((halves a (p 0)).2, (halves (a+ξ) (p 1)).2))

theorem inputHalves_law {ν : Fin 2 → Measure PinnedPath} [∀ i, IsProbabilityMeasure (ν i)]
    {a ξ : ℝ} (hb : is_two_sided_brownian_with_drift Subtype.val (ν 0) 2 (2*a))
    (hz : is_two_sided_brownian_with_drift Subtype.val (ν 1) 2 (2*(a+ξ))) :
    MeasurePreserving (inputHalves a ξ) (Measure.pi ν) (wiener.prod wiener) := by
  have hs := ((halves_law hb).prod (halves_law hz)).comp (measurePreserving_piFinTwo ν)
  have h := measurePreserving_prodAssoc wiener wiener (wiener.prod wiener)
  have k := measurePreserving_prodAssoc wiener wiener wiener
  have htr := k.comp (((measurePreserving_swap (μ := wiener) (ν := wiener)).prod
    (MeasurePreserving.id wiener)).comp k.symm)
  have hswap := h.symm.comp (((MeasurePreserving.id wiener).prod htr).comp h)
  exact (pathDiff_law.prod pathDiff_law).comp (hswap.comp hs)

end
end StationaryHorizon
