import StationaryHorizon.Main

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

/-- Lemma 3.1 for the directed landscape. -/
theorem landscape_markov {n : ℕ} {τ : Fin (n+2) → ℝ} {P : ProbabilityMeasure LandscapeField}
    {σ : ProbabilityMeasure SheetField} (hσ : IsAirySheet σ)
    (hp : IsContinuumLandscapeLaw σ P)
    (ht : StrictMono τ) (u : YState) :
    P.toMeasure.map (fun g => (yHistory τ u g, yFlow g u (τ 0) (τ (Fin.last n).succ))) =
      ((P.toMeasure.map (yHistory τ u)).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet
          (τ (Fin.last n).succ - τ (Fin.last n).castSucc)
          (sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr (le_refl (Fin.last n)))))))).map extendHistory := by
  exact markov_history hp (landscape_regular ⟨σ,hσ,hp⟩) ht u

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath}

/-- Uniqueness in the direction path space, as in the remark following
Theorem 2.1. The state may be coupled arbitrarily with the environment. -/
theorem unique_Y (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q)
    (hm : Measurable L) (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (ha : HorizonLaws Q G)
    (hi : IndepFun (forwardSheets ∘ L) G Q)
    {W : Ω → YState} (hw : Measurable W)
    (hs : ∀ t : ℝ, 0 < t → IdentDistrib (fun ω => yFlow (L ω) (W ω) 0 t) W Q Q) :
    IdentDistrib (fun ω => (W ω).val)
      (fun ω : Ω => (⟨fun r => (G ω r).val, hd ω⟩ : DirectionPath)) Q Q := by
  have hr : ∀ᵐ ω ∂Q, RegularLandscape (L ω) := by
    refine ae_of_ae_map hl.aemeasurable (p := RegularLandscape) ?_
    rw [hl.map_eq]
    exact landscape_regular hp
  obtain ⟨hc,ht⟩ := landscape_comparison_inputs hp hl hm hg hd ha hi (landscape_bound_ae hp hl)
  refine cadlag_law (measurable_subtype_coe.comp hw) ((measurable_iff_eval _).mpr
    fun r => measurable_subtype_coe.comp (hg r)) ?_
  intro k d _
  let E := fun w : YState => fun i => w.val.val (d i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    (measurable_eval (d i)).comp measurable_subtype_coe
  let F := fun ω i => extendedPath (yProfile (W ω) (d i))
  let X := fun t ω => E (yFlow (L ω) (W ω) 0 t)
  have hu : ∀ᵐ ω ∂Q, ∀ i, IsUC (F ω i) ∧ PrescribedDrift (F ω i) (d i) :=
    .of_forall fun ω i => ⟨((W ω).property.2 (d i)).admissible,((W ω).property.2 (d i)).1⟩
  have hx (t : ℝ) : Measurable (X t) :=
    hE.comp ((measurable_yFlow 0 t).comp (hm.prodMk hw))
  refine invariant_path_law (ha.path_convergence hg hd hc ht hu
    (fun t => (hx t).aemeasurable) ?_) (fun t h => (hs t h).comp hE)
  intro t h
  filter_upwards [hr] with ω hω i x
  exact hω.yFlow_apply _ h _ _

end
end StationaryHorizon
