import StationaryHorizon.TanakaStep

open MeasureTheory ProbabilityTheory PathLaws Set Filter
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

noncomputable section

def signInput (z : ℝ≥0 × WienerPath) := reverseSign (z.2 z.1)

theorem signInput_measurable : Measurable signInput :=
  reverseSign_measurable.comp (continuous_snd.eval continuous_fst).measurable

theorem signInput_mem (T : ℝ≥0) : MemLp signInput 2 (timeProbabilityMeasure T wiener) := by
  have : IsFiniteMeasure (timeProbabilityMeasure T wiener) := by
    unfold timeProbabilityMeasure
    infer_instance
  exact MemLp.of_bound signInput_measurable.aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_eq_abs,signInput,reverseSign_abs])

theorem nonzero_time_ae (T : ℝ≥0) :
    ∀ᵐ z ∂timeProbabilityMeasure T wiener, z.2 z.1 ≠ 0 := by
  have h : Measurable (fun z : ℝ≥0 × WienerPath => z.2 z.1) :=
    (continuous_snd.eval continuous_fst).measurable
  have hs : MeasurableSet {z : ℝ≥0 × WienerPath | z.2 z.1 ≠ 0} :=
    (measurableSet_eq_fun h measurable_const).compl
  have hp := Measure.ae_ae_of_ae_prod (ae_timeProbabilityMeasure_mem_Ioc T wiener)
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  filter_upwards [hp] with t ht
  have ht' : 0 < t := ht.exists.choose_spec.1
  have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht'.ne'
  have he := DL.standardWienerPathLaw_isBrownian.hasLaw_eval t
  apply ae_of_ae_map he.aemeasurable (p := fun x => x ≠ 0)
  rw [he.map_eq]
  exact Measure.ae_ne _ _

theorem signInput_limit (T : ℝ≥0) :
    ∀ᵐ z ∂timeProbabilityMeasure T wiener,
      Tendsto (fun n => (tanakaStep (TimePartition.uniform T n)).process z.1 z.2)
        atTop (𝓝 (signInput z)) := by
  filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T wiener,nonzero_time_ae T] with z ht hz
  let p := TimePartition.uniform T
  let u : Iic T := ⟨z.1,ht.2⟩
  choose k hk using fun n => (p n).exists_cell u ht.1
  have hl := TimePartition.tendsto_cell_left p (TimePartition.tendsto_mesh_uniform T) u k hk
  have hc : ContinuousAt reverseSign (z.2 z.1) := by
    rcases hz.lt_or_gt with h|h
    · refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with x hx
      exact (ite_eq_right (not_le.mpr hx)).symm
    · refine (continuousAt_const (y := (-1:ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with x hx
      exact (ite_eq_left (le_of_lt hx)).symm
  have hf : Tendsto (fun n => z.2 ((p n).point (k n).castSucc)) atTop (𝓝 (z.2 z.1)) :=
    (z.2.continuous.comp continuous_subtype_val).continuousAt.tendsto.comp hl
  exact (hc.tendsto.comp hf).congr fun n => (tanakaStep_cell (p n) z.2 u (k n) (hk n)).symm

end
end StationaryHorizon
