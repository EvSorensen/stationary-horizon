import StationaryHorizon.HorizonReflection
import StationaryHorizon.Uniqueness
import StationaryHorizon.Construction
import StationaryHorizon.ExpectedJumps

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Corollary D.6. The reflected process uses the left limit at the
negated direction. The equality holds simultaneously at all directions. -/
theorem HorizonLaws.reflection (h : HorizonLaws P G)
    (hm : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun d => (G ω d).val,hd ω⟩) P P ∧
      ∀ᵐ ω ∂P, ∀ d x : ℝ, (Y ω).val d x = leftProfile (G ω) (-d) (-x) := by
  obtain ⟨Y,hy,he⟩ := h.reflect.cadlag_modification
    (fun d => measurable_reversePath.comp (hm (-d)))
  have hG : Measurable (fun ω => (⟨fun d => (G ω d).val,hd ω⟩ : CadlagPath C(ℝ, ℝ))) :=
    (measurable_iff_eval _).mpr fun t => measurable_subtype_coe.comp (hm t)
  refine ⟨Y,hy,cadlag_law hy hG ?_,?_⟩
  · intro n a ha
    have hi := (h.reflect.finite_unique h ha).comp
      (Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i))
    refine (IdentDistrib.of_ae_eq hi.aemeasurable_fst ?_).symm.trans hi
    filter_upwards [ae_all_iff.mpr (fun i => he (a i))] with ω hw
    exact funext hw
  · filter_upwards [ae_all_iff.mpr (fun q : ℚ => he (q:ℝ))] with ω hw
    intro d x
    obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
      (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) d
    have hr : Tendsto (fun k => (u k : ℝ)) atTop (𝓝[>] d) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hu⟩
    have hl : Tendsto (fun k => -(u k : ℝ)) atTop (𝓝[<] (-d)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.neg,.of_forall fun k => mem_Iio.mpr (neg_lt_neg (hu k))⟩
    have hy' : Tendsto (fun k => (Y ω).val (u k) x) atTop (𝓝 ((Y ω).val d x)) :=
      ((continuous_eval_const x).tendsto _).comp (((Y ω).property.isRightContinuous d).tendsto.comp hr)
    apply tendsto_nhds_unique hy'
    exact ((leftProfile_limit (hd ω) (-x) (-d)).comp hl).congr fun k =>
      congrArg (fun p : C(ℝ, ℝ) => p x) (hw (u k))

end StationaryHorizon
