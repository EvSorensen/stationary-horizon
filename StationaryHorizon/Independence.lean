module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Independence.Process.Basic

@[expose] public section

/-! Closure of independence under almost sure pointwise limits, for use at
a fixed cut in the two-sided Brownian queue. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E F : Type*} [MetricSpace E] [MetricSpace F]
  [SecondCountableTopology E] [SecondCountableTopology F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

theorem independent_limit {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {U : Ω → E} {V : Ω → F}
    (hx : ∀ n, AEMeasurable (X n) P) (hy : ∀ n, AEMeasurable (Y n) P)
    (hi : ∀ n, IndepFun (X n) (Y n) P)
    (hu : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (U ω)))
    (hv : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (V ω))) :
    IndepFun U V P := by
  have mu := aemeasurable_of_tendsto_metrizable_ae' hx hu
  have mv := aemeasurable_of_tendsto_metrizable_ae' hy hv
  have tx := (tendstoInDistribution_of_ae_tendsto hx mu hu).tendsto
  have ty := (tendstoInDistribution_of_ae_tendsto hy mv hv).tendsto
  have tp := (ProbabilityMeasure.continuous_prod.tendsto _).comp (tx.prodMk_nhds ty)
  have tj := (tendstoInDistribution_of_ae_tendsto
    (fun n => (hx n).prodMk (hy n)) (mu.prodMk mv)
    ((hu.and hv).mono fun ω h => h.1.prodMk_nhds h.2)).tendsto
  apply (indepFun_iff_map_prod_eq_prod_map_map mu mv).mpr
  have eq := tendsto_nhds_unique (X := ProbabilityMeasure (E × F)) tp (tj.congr' (Eventually.of_forall fun n =>
    Subtype.ext ((hi n).map_prod_eq_prod_map_map (hx n) (hy n))))
  exact congrArg (fun p : ProbabilityMeasure (E × F) => p.val) eq.symm

theorem independent_process_limit {S T : Type*}
    {X : ℕ → Ω → S → E} {Y : ℕ → Ω → T → F} {U : Ω → S → E} {V : Ω → T → F}
    (hx : ∀ n s, AEMeasurable (fun ω => X n ω s) P)
    (hy : ∀ n t, AEMeasurable (fun ω => Y n ω t) P)
    (hi : ∀ n, IndepFun (X n) (Y n) P)
    (hu : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun n => X n ω s) atTop (𝓝 (U ω s)))
    (hv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => Y n ω t) atTop (𝓝 (V ω t))) :
    IndepFun U V P := by
  refine IndepFun.process_indepFun_process₀ (X := fun s ω => U ω s) (Y := fun t ω => V ω t)
    (fun s => aemeasurable_of_tendsto_metrizable_ae' (fun n => hx n s) (hu.mono fun ω h => h s))
    (fun t => aemeasurable_of_tendsto_metrizable_ae' (fun n => hy n t) (hv.mono fun ω h => h t)) ?_
  intro I J
  refine independent_limit (X := fun n ω (i : I) => X n ω i) (Y := fun n ω (j : J) => Y n ω j)
    (fun n => AEMeasurable.of_eval fun i => hx n i)
    (fun n => AEMeasurable.of_eval fun j => hy n j) ?_ ?_ ?_
  · intro n
    exact (hi n).comp (Measurable.of_eval fun i : I => measurable_pi_apply i.val)
      (Measurable.of_eval fun j : J => measurable_pi_apply j.val)
  · exact hu.mono fun ω h => tendsto_pi_nhds.mpr fun i => h i
  · exact hv.mono fun ω h => tendsto_pi_nhds.mpr fun j => h j

end StationaryHorizon

