module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

/-! Transfer an invariant law through pointwise almost sure convergence.
Continuous sample paths allow us to work with finite evaluations only. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem law_limit {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Y Z : Ω → E}
    (h : ∀ n, IdentDistrib (X n) Y P P)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    IdentDistrib Z Y P P := by
  have hm : ∀ n, AEMeasurable (X n) P := fun n => (h n).aemeasurable_fst
  have hz := aemeasurable_of_tendsto_metrizable_ae' hm ht
  refine ⟨hz, (h 0).aemeasurable_snd, ?_⟩
  have hy : TendstoInDistribution X atTop Y (fun _ => P) P :=
    tendstoInDistribution_of_identDistrib 0 (fun n => (h 0).trans (h n).symm) (h 0)
  exact tendstoInDistribution_unique X (tendstoInDistribution_of_ae_tendsto hm hz ht) hy

/-- Equality of joint continuous path laws survives pointwise convergence. -/
theorem path_law_limit {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] {X : ℕ → Ω → C(ℝ, E)} {Y Z : Ω → C(ℝ, E)}
    (h : ∀ n, IdentDistrib (X n) Y P P)
    (ht : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => X n ω t) atTop (𝓝 (Z ω t))) :
    IdentDistrib Z Y P P := by
  apply PathLaws.identDistrib_continuous_of_fin_eval _ (h 0).aemeasurable_snd
  · intro k t
    have he : Measurable (fun f : C(ℝ, E) => fun i : Fin k => f (t i)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
    refine law_limit (fun n => (h n).comp he) ?_
    filter_upwards [ht] with ω hω
    exact tendsto_pi_nhds.mpr fun i => hω (t i)
  · apply PathLaws.aemeasurable_continuousMap_of_eval
    intro t
    exact aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((h n).comp (ContinuousMap.measurable_eval t)).aemeasurable_fst)
      (ht.mono fun ω hω => hω t)

end StationaryHorizon
