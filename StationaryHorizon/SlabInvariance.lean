import StationaryHorizon.Flip
import StationaryHorizon.Main

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath}

/-- Invariance across a slab starting at any real time. -/
theorem slab_invariance (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun L G Q)
    {s t : ℝ} (ht : s < t) :
    ∃ Y : Ω → DirectionPath, Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun d => (G ω d).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ d x, (Y ω).val d x =
        evolve (landscapeValue (L ω)) (extendedPath (G ω d)) s t x -
        evolve (landscapeValue (L ω)) (extendedPath (G ω d)) s t 0 := by
  obtain ⟨σ,hσ,h⟩ := hp
  obtain ⟨Y,hy,he,hp⟩ := airySheet_invariance σ hσ (sub_pos.mpr ht)
    ((measurable_slab ht).comp hm) (slab_law h hl ht) hg hd ha
    (hi.comp (measurable_slab ht) measurable_id)
  refine ⟨Y,hy,he,?_⟩
  filter_upwards [hp] with ω hw d x
  have hx := evolve_sheet (landscapeValue_eq (L ω) ht) (hw d).1
  exact ((hw d).2 x).trans (congrArg₂ (· - ·) (hx x).symm (hx 0).symm)

theorem flip_preserving (hp : IsDirectedLandscapeLaw P) :
    MeasurePreserving flipField P.toMeasure P.toMeasure := by
  obtain ⟨σ,hσ,h⟩ := hp
  exact ⟨flipField.measurable,congrArg ProbabilityMeasure.toMeasure (flip_law hσ h)⟩

omit [IsProbabilityMeasure Q] in
theorem regular_of_law (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q) :
    ∀ᵐ ω ∂Q, RegularLandscape (L ω) := by
  refine ae_of_ae_map hl.aemeasurable (p := RegularLandscape) ?_
  rw [hl.map_eq]
  exact landscape_regular hp

end
end StationaryHorizon
