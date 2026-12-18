import StationaryHorizon.FamilyOrder
import StationaryHorizon.SheetCadlag

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

theorem pinned_brownian_unique {μ ν : Measure PinnedPath} {v m : ℝ}
    (hμ : is_two_sided_brownian_with_drift Subtype.val μ v m)
    (hν : is_two_sided_brownian_with_drift Subtype.val ν v m) : μ = ν := by
  have hpin : MeasurableSet {p : C(ℝ, ℝ) | p 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  apply (MeasurableEmbedding.subtype_coe hpin).map_injective
  exact (identDistrib_two_sided_brownian_with_drift_provider μ ν _ _ _ _ hμ hν).map_eq

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {G : Ω → ℝ → PinnedPath} {H : Ω' → ℝ → PinnedPath}

theorem HorizonLaws.finite_unique (h : HorizonLaws P G) (h' : HorizonLaws Q H)
    {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    IdentDistrib (fun ω i => G ω (a i)) (fun ω i => H ω (a i)) P Q := by
  obtain ⟨μ, _, hb, hi⟩ := h n a ha
  obtain ⟨ν, _, hb', hi'⟩ := h' n a ha
  have he : μ = ν := funext fun i => pinned_brownian_unique (hb i) (hb' i)
  subst ν
  exact hi.identDistrib hi'

/-- Uniqueness in law of the càdlàg process specified by the Brownian
queue prescription. The two realizations may live on different spaces. -/
theorem HorizonLaws.unique [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : HorizonLaws P G) (h' : HorizonLaws Q H)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (hm' : ∀ t, Measurable (fun ω => H ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (hd' : ∀ ω, IsCadlag (fun t => (H ω t).val)) :
    IdentDistrib (fun ω => (⟨fun t => (G ω t).val, hd ω⟩ : CadlagPath C(ℝ, ℝ)))
      (fun ω => (⟨fun t => (H ω t).val, hd' ω⟩ : CadlagPath C(ℝ, ℝ))) P Q := by
  refine cadlag_law ((measurable_iff_eval _).mpr fun t => measurable_subtype_coe.comp (hm t))
    ((measurable_iff_eval _).mpr fun t => measurable_subtype_coe.comp (hm' t)) ?_
  intro n a ha
  exact (h.finite_unique h' ha).comp
    (Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i))

end StationaryHorizon
