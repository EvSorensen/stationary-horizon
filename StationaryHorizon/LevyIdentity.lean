import StationaryHorizon.LocalTimeLaw

open PathLaws MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace StationaryHorizon

/-- Lévy's identity for the marginal process of local times.
The proof uses predictable sign transforms, followed by a uniform
approximation to the Tanaka integral on each compact interval. -/
theorem levy_record_law : NormalizedLocalTimeLaw (restartLaw 0) := by
  intro T
  obtain ⟨I,hI,ns,hns,ha⟩ := signIntegral_exists T
  refine ⟨I,hI,?_⟩
  obtain ⟨f,_,hf⟩ := hI
  let X := fun (u : Iic T) (w : WienerPath) => 2 * (|w u|+I u w)
  have hm (u : Iic T) : Measurable (X u) :=
    measurable_const.mul ((ContinuousMap.measurable_eval u.val).abs.add
      ((hf.1 u).mono (pathFiltration.le u.val) le_rfl))
  have hc : ∀ᵐ w ∂wiener, Continuous (fun u => X u w) := by
    filter_upwards [hf.2.1] with w hw
    exact continuous_const.mul ((w.continuous.comp continuous_subtype_val).abs.add hw)
  obtain ⟨L,hmL,hL⟩ := exists_measurable_continuousMap_version hm hc
  refine ⟨L,⟨hmL.aemeasurable,?_⟩,hL⟩
  let p := fun n => TimePartition.uniform T (ns n)
  let Y := localRestriction T ∘ recordPath ∘ driftDriver 0
  have hy : Measurable Y := (localRestriction_measurable T).comp
    (recordPath_measurable.comp (measurable_driftDriver 0))
  have hi (n : ℕ) : IdentDistrib (Y ∘ signPath (p n)) Y wiener wiener := by
    have hr : MeasurePreserving (signPath (p n)) wiener wiener :=
      tanakaTransform_preserves (p n) Finset.univ
    refine ⟨(hy.comp hr.measurable).aemeasurable,hy.aemeasurable,?_⟩
    rw [← Measure.map_map hy hr.measurable,hr.map_eq]
  have ht : ∀ᵐ w ∂wiener, Tendsto (fun n => Y (signPath (p n) w)) atTop (𝓝 (L w)) := by
    filter_upwards [ha,hL,DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero]
      with w hw he h0
    exact tanaka_record_limit h0 (fun u => I u w) (L w) he p
      ((TimePartition.tendsto_mesh_uniform T).comp hns.tendsto_atTop) hw
  rw [restartLaw,Measure.map_map (localRestriction_measurable T)
    (recordPath_measurable.comp (measurable_driftDriver 0))]
  exact (law_limit hi ht).map_eq

end StationaryHorizon
