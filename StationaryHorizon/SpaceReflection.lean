import StationaryHorizon.Interchange
import PathLaws.Brownian.DriftedLawsAux

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

def reverseSpace (p : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  p.comp ⟨fun x => -x,continuous_neg⟩

theorem measurable_reverseSpace : Measurable reverseSpace :=
  ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (-x)

def reversePath (p : PinnedPath) : PinnedPath :=
  ⟨reverseSpace p.val,by change p (-0) = 0; rw [neg_zero,p.property]⟩

theorem measurable_reversePath : Measurable reversePath :=
  by apply Measurable.subtype_mk; exact measurable_reverseSpace.comp measurable_subtype_coe

theorem reversePath_twice (p : PinnedPath) : reversePath (reversePath p) = p := by
  apply Subtype.ext
  ext x
  change p (- -x) = p x
  rw [neg_neg]

theorem reverse_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → PinnedPath} {d m : ℝ}
    (h : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P d m) :
    is_two_sided_brownian_with_drift (fun ω => (reversePath (B ω)).val) P d (-m) := by
  have he : (fun ω => (reversePath (B ω)).val) =
      fun ω => rescaleBrownianPath (-1) 1 (B ω).val := by
    funext ω
    ext x
    simp [reversePath,reverseSpace,rescaleBrownianPath]
  rw [he]
  exact is_two_sided_brownian_with_drift_reflect_provider P _ _ _ h

end
end StationaryHorizon
