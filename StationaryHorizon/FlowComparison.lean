import StationaryHorizon.EvolutionVersion
import StationaryHorizon.LandscapeStationarity
import StationaryHorizon.PathConvergence
import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath} {k : ℕ} {F : Ω → UCVector k}

/-- Versions of the recentered evolution as both continuous paths and UC profiles. -/
structure EvolutionVersions (Q : Measure Ω) (L : Ω → LandscapeField) (F : Ω → UCVector k)
    (X : ℝ → Ω → Fin k → C(ℝ, ℝ)) (U : ℝ → Ω → UCVector k) : Prop where
  paths : ∀ t, Measurable (X t)
  profiles : ∀ t, Measurable (U t)
  formula : ∀ t, 0 < t → ∀ᵐ ω ∂Q, ∀ i y, X t ω i y = centeredEvolution (L ω) (F ω) t i y
  agree : ∀ t, ∀ᵐ ω ∂Q, ∀ i y, (U t ω).val i y = (X t ω i y : EReal)

omit [IsProbabilityMeasure Q] in
theorem evolution_versions (hl : Measurable L) (hf : Measurable F)
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C) :
    ∃ X U, EvolutionVersions Q L F X U := by
  have h (t : ℝ) : ∃ X : Ω → Fin k → C(ℝ, ℝ), Measurable X ∧
      (0 < t → ∀ᵐ ω ∂Q, ∀ i y, X ω i y = centeredEvolution (L ω) (F ω) t i y) ∧
      ∀ᵐ ω ∂Q, ∀ i, IsUC (fun y => (X ω i y : EReal)) := by
    by_cases ht : 0 < t
    · obtain ⟨X,hx,he⟩ := evolution_version hl hf hb ht
      exact ⟨X,hx,fun _ => he.mono fun _ hw i => (hw i).1,
        he.mono fun _ hw i => (hw i).2⟩
    · exact ⟨fun _ _ => 0,measurable_const,fun hp => False.elim (ht hp),
        .of_forall fun _ _ => continuous_path_uc (f := 0) one_pos one_pos
          (by intro y; simp; positivity)⟩
  choose X hx he hu using h
  choose U hm ha using fun t => UCVector.version (hx t) (hu t)
  exact ⟨X,U,hx,hm,he,ha⟩

theorem HorizonLaws.profile_version (h : HorizonLaws Q G)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (d : Fin k → ℝ) :
    ∃ V : Ω → UCVector k, Measurable V ∧
      ∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (G ω (d i) x : EReal) := by
  refine UCVector.version (X := fun ω i => (G ω (d i)).val)
    (Measurable.of_eval fun i => measurable_subtype_coe.comp (hg (d i))) ?_
  exact ae_all_iff.mpr fun i => (h.comparison_profile hd (d i)).mono fun _ hu => hu.1

/-- The directed landscape law and B.2 give all of the pathwise estimates
and the fixed-time stationarity needed in the comparison argument. -/
theorem landscape_comparison_inputs (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (ha : HorizonLaws Q G)
    (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hb : ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C) :
    (∀ᵐ ω ∂Q, SliceContinuous (landscapeValue (L ω)) 0 ∧ Quadrangle (landscapeValue (L ω)) ∧
      ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C) ∧
    (∀ t : ℝ, 0 < t → ∃ Y : Ω → CadlagPath C(ℝ, ℝ),
      IdentDistrib Y (fun ω => ⟨fun u => (G ω u).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ u x, (Y ω).val u x = horizonFlow (landscapeValue ∘ L) G ω t u x -
        horizonFlow (landscapeValue ∘ L) G ω t u 0) := by
  obtain ⟨σ,hσ,h⟩ := hp
  constructor
  · filter_upwards [landscape_quadrangle hσ h hl,hb] with ω hq hc
    exact ⟨landscape_slice_continuous _ _,hq,hc⟩
  intro t ht
  obtain ⟨Y,_,he,hy⟩ := landscape_invariance hσ h hl hm hg hd ha hi t ht
  exact ⟨Y,he,hy⟩

end
end StationaryHorizon
