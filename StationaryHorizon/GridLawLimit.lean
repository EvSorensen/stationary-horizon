import StationaryHorizon.GridReward
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Filter Topology

namespace StationaryHorizon

theorem preserving_of_ae_limit {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℕ → Ω → E} {g : Ω → E} (h : ∀ n, MeasurePreserving (f n) P Q)
    (hm : Measurable g) (ht : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    MeasurePreserving g P Q := by
  have hl := (tendstoInDistribution_of_ae_tendsto
    (fun n => (h n).measurable.aemeasurable) hm.aemeasurable ht).tendsto
  let R : ProbabilityMeasure E := ⟨Q,inferInstance⟩
  let L : ProbabilityMeasure E := ⟨P.map g,(Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable).mpr inferInstance⟩
  have hc : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
  have he : Tendsto (fun _ : ℕ => R) atTop (𝓝 L) := by
    exact hl.congr (fun n => by apply Subtype.ext; exact (h n).map_eq)
  exact ⟨hm,congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique he hc)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {W I : Ω → GridRow}

theorem gridS_measurable (hw : Measurable W) (hi : Measurable I) :
    Measurable (fun p => gridS (W p) (I p)) := by
  apply Measurable.of_eval
  intro m
  have he (p : Ω) : gridS (W p) (I p) m = ⨆ n, gridReward (W p) (I p) m n := by
    rw [gridS,← grid_reward_range]
    rfl
  simp only [he]
  apply Measurable.iSup
  intro n
  unfold gridReward backSum
  apply Measurable.sub
  · apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply (m-i)).comp hw
  · apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply (m-i)).comp hi

theorem gridD_measurable (hw : Measurable W) (hi : Measurable I) :
    Measurable (fun p => gridD (W p) (I p)) := by
  apply Measurable.of_eval
  intro m
  have hs := gridS_measurable hw hi
  exact (((measurable_pi_apply m).comp hi).add ((measurable_pi_apply m).comp hs)).sub
    ((measurable_pi_apply (m-1)).comp hs)

end StationaryHorizon
