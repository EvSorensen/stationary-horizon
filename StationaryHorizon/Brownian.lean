module

public import StationaryHorizon.Burke
public import StationaryHorizon.Marginal
public import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {d a : ℝ} {B : Ω → PinnedPath}

theorem pinned_brownian_measurable
    (h : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P d a) :
    AEMeasurable B P := by
  have hs : MeasurableSet {p : C(ℝ, ℝ) | p 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  exact (MeasurableEmbedding.subtype_coe hs).aemeasurable_comp_iff.mp
    (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P _ d a h).1

/-- Remark D.2, for arbitrary common variance rate and strictly ordered drifts.
The paper uses d = 2 and a i = 2 * ξ i. -/
theorem brownian_horizon_marginal [IsProbabilityMeasure P] {n : ℕ}
    {p : Fin n → Ω → PinnedPath} {m : Fin n → ℝ}
    (hm : StrictMono m) (hi : iIndepFun p P)
    (hp : ∀ j, is_two_sided_brownian_with_drift (fun ω => (p j ω).1) P d (m j))
    (i : Fin n) :
    is_two_sided_brownian_with_drift
      (fun ω => (horizon n (fun j => p j ω) i).1) P d (m i) := by
  have h := horizon_marginal (fun j => pinned_brownian_measurable (hp j)) hi
    (fun j k hjk => brownian_burke (hm hjk) (hp j) (hp k) (hi.indepFun hjk.ne)) i
  exact brownian_drift_of_identDistrib (hp i) (h.symm.comp measurable_subtype_coe)

end StationaryHorizon
