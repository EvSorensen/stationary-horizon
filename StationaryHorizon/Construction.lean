import StationaryHorizon.RightLimit

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

omit [IsProbabilityMeasure P] in
/-- Restrict to the rational directions on a measurable full event. -/
theorem HorizonLaws.rational_version (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) :
    ∃ R : Ω → MonotoneRationalProfiles, Measurable R ∧
      ∀ᵐ ω ∂P, ∀ q : ℚ, (R ω).val q = (G ω q).val := by
  classical
  let F (ω : Ω) (q : ℚ) := (G ω q).val
  have ho : ∀ᵐ ω ∂P, monotone_increments (F ω) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hlt : i < j
    · have ht : (i : ℝ) < j := Rat.cast_lt.mpr hlt
      exact (h.pair_order ht).mono fun _ hw _ => hw
    · filter_upwards with ω
      intro hij
      rw [le_antisymm hij (le_of_not_gt hlt)]
      exact fun _ _ _ => le_rfl
  obtain ⟨s, hs, hsm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ho)
  let R (ω : Ω) : ℚ → C(ℝ, ℝ) := s.piecewise (fun _ => 0) F ω
  have hr (ω : Ω) : pinned_profiles (R ω) ∧ monotone_increments (R ω) := by
    by_cases hw : ω ∈ s
    · unfold R
      rw [piecewise_eq_of_mem _ _ _ hw]
      exact ⟨fun _ => rfl, fun _ _ _ _ _ _ => le_rfl⟩
    · unfold R
      rw [piecewise_eq_of_notMem _ _ _ hw]
      exact ⟨fun q => (G ω q).2, by_contra fun hn => hw (hs hn)⟩
  have hf : Measurable F := Measurable.of_eval fun q => measurable_subtype_coe.comp (hm q)
  have hm' : Measurable R := measurable_const.piecewise hsm hf
  refine ⟨fun ω => ⟨R ω, hr ω⟩, hm'.subtype_mk, ?_⟩
  have he : ∀ᵐ ω ∂P, ω ∉ s := by simpa [ae_iff] using hz
  filter_upwards [he] with ω hw
  intro q
  change R ω q = F ω q
  rw [show R ω = F ω from piecewise_eq_of_notMem _ _ _ hw]

theorem HorizonLaws.cadlag_modification (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) :
    ∃ F : Ω → CadlagPath C(ℝ, ℝ), Measurable F ∧
      ∀ t, (fun ω => (G ω t).val) =ᵐ[P] (fun ω => (F ω).val t) := by
  obtain ⟨R, hr, he⟩ := h.rational_version hm
  obtain ⟨E, ⟨hE, ht⟩, _⟩ := existsUnique_measurable_cadlag_extension
  refine ⟨E ∘ R, hE.comp hr, fun t => ?_⟩
  obtain ⟨u, _, hu, htu⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) t
  have hlim : Tendsto u atTop (rationalAbove t) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨htu, .of_forall hu⟩)
  refine h.right_eq (u := fun k => (u k : ℝ)) hu htu ?_
  filter_upwards [he] with ω hw
  exact ((ht (R ω) t).comp hlim).congr (fun k => hw (u k))

/-- Realization of the Brownian stationary horizon with its prescribed
finite-dimensional distributions and càdlàg dependence on direction. -/
theorem cadlag_horizon_exists :
    ∃ (P : Measure (ℝ → PinnedPath)) (G : (ℝ → PinnedPath) → ℝ → PinnedPath),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (fun ω => G ω t)) ∧
      (∀ ω, IsCadlag (fun t => (G ω t).val)) ∧ HorizonLaws P G := by
  obtain ⟨P, hp, h⟩ := horizon_process_exists
  obtain ⟨F, hf, he⟩ := h.cadlag_modification (fun t => measurable_pi_apply t)
  let H (f : C(ℝ, ℝ)) := (pinPath f).val
  have hc : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.sub ((continuous_eval_const 0).comp continuous_fst)
  let G (ω : ℝ → PinnedPath) (t : ℝ) := pinPath ((F ω).val t)
  refine ⟨P, G, hp, fun t => measurable_pinPath.comp ((measurable_eval t).comp hf), ?_, ?_⟩
  · intro ω
    exact (F ω).property.continuous_comp hc
  · intro n a ha
    obtain ⟨ν, hν, hb, hl⟩ := h n a ha
    refine ⟨ν, hν, hb, (IdentDistrib.of_ae_eq hl.aemeasurable ?_).hasLaw hl⟩
    filter_upwards [ae_all_iff.mpr (fun i => he (a i))] with ω hw
    funext i
    apply Subtype.ext
    change (ω (a i)).val = (pinPath ((F ω).val (a i))).val
    rw [← hw i]
    exact (pinPath_eq (ω (a i)).2).symm

end StationaryHorizon
