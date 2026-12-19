import StationaryHorizon.RectangleCover

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- The rectangle data determine a continuous landscape uniquely. -/
theorem physicalRestrictions_injective : Function.Injective physicalRestrictions := by
  intro g h he
  ext z
  obtain ⟨i,hi⟩ := liftedRectangle_interior_cover z
  have hm : z ∈ strictTimeLiftedRectangle i := interior_subset hi
  exact congrArg (fun b : BoxPaths => b i ⟨z.val,hm⟩) he

/-- Simultaneously recover the fields from all the limiting coordinates.
Only the one-field marginals must be supported on compatible families. -/
theorem recover_landscapes {J : Type*} [Countable J] {Q : ProbabilityMeasure (J → BoxPaths)}
    {D : ProbabilityMeasure LandscapeField}
    (hq : ∀ j, Q.map (fun b => b j) = D.map physicalRestrictions) :
    ∃ G : BoxPaths → LandscapeField, Measurable G ∧
      (∀ j, MeasurePreserving (fun b => G (b j)) Q.toMeasure D.toMeasure) ∧
      ∀ᵐ b ∂Q.toMeasure, ∀ j, b j = physicalRestrictions (G (b j)) := by
  have hf := MeasurableEmbedding.subtype_coe (isClosed_compatible strictTimeRectangle).measurableSet
  obtain ⟨G,hG,hglue⟩ := hf.exists_measurable_extend measurable_gluePhysicalPaths (fun _ => ⟨0⟩)
  have hid : G ∘ physicalRestrictions = id := by
    funext g
    have hc : Compatible strictTimeRectangle (physicalRestrictions g) := by
      intro i j x hi hj
      rfl
    have he := congrFun hglue ⟨physicalRestrictions g,hc⟩
    change G (physicalRestrictions g) = gluePhysicalPaths ⟨physicalRestrictions g,hc⟩ at he
    apply physicalRestrictions_injective
    rw [Function.comp_apply,he,physicalRestrictions_gluePhysicalPaths]
    rfl
  have hm (j : J) : MeasurePreserving (fun b => b j) Q.toMeasure
      (D.toMeasure.map physicalRestrictions) :=
    ⟨measurable_pi_apply j,congrArg ProbabilityMeasure.toMeasure (hq j)⟩
  have hg : MeasurePreserving G (D.toMeasure.map physicalRestrictions) D.toMeasure := by
    refine ⟨hG,?_⟩
    rw [Measure.map_map hG measurable_physicalRestrictions, hid, Measure.map_id]
  refine ⟨G,hG,fun j => hg.comp (hm j),ae_all_iff.mpr fun j => ?_⟩
  have he : ∀ᵐ b ∂D.toMeasure.map physicalRestrictions, b = physicalRestrictions (G b) := by
    apply (ae_map_iff measurable_physicalRestrictions.aemeasurable
      (measurableSet_eq_fun measurable_id (measurable_physicalRestrictions.comp hG))).mpr
    exact .of_forall fun g => congrArg physicalRestrictions (congrFun hid g).symm
  exact (hm j).quasiMeasurePreserving.ae he

end
end StationaryHorizon
