import StationaryHorizon.DOV
import StationaryHorizon.LandscapeSlab
import StationaryHorizon.Attractiveness

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag Set

namespace StationaryHorizon

noncomputable section

def forwardSheets (g : LandscapeField) (t : Ioi (0:ℝ)) :=
  continuumLandscapeSlab 0 t.val t.2 g

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}
    {L : Ω → LandscapeField} {G : Ω → ℝ → PinnedPath}

omit [IsProbabilityMeasure Q] in
theorem landscape_quadrangle (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) :
    ∀ᵐ ω ∂Q, Quadrangle (landscapeValue (L ω)) := by
  apply all_slabs_ordered
  intro s t hst
  have hd := sub_pos.mpr hst
  have hi := slab_law h hl hst
  have hm := measurable_rescaleSheet ((t-s)^(-(2:ℝ)/3)) ((t-s)^((1:ℝ)/3))
  have ho : ∀ᵐ f ∂σ.toMeasure, OrderedSheet
      (rescaleSheet ((t-s)^(-(2:ℝ)/3)) ((t-s)^((1:ℝ)/3)) f) :=
    (airySheet_ordered σ hσ).mono fun _ hw => hw.rescale (by positivity) (by positivity)
  apply (ae_map_iff hi.1 measurableSet_orderedSheet).mp
  rw [hi.2]
  exact (ae_map_iff hm.aemeasurable measurableSet_orderedSheet).mpr ho

/-- Theorem 2.1 (invariance). Independence is required only of the forward
slices out of time zero. The exceptional set at fixed time works for all
directions and spatial locations. -/
theorem landscape_invariance (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun (forwardSheets ∘ L) G Q)
    (t : ℝ) (ht : 0 < t) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun d => (G ω d).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ d x, (Y ω).val d x = horizonFlow (landscapeValue ∘ L) G ω t d x -
        horizonFlow (landscapeValue ∘ L) G ω t d 0 := by
  have hind : IndepFun (continuumLandscapeSlab 0 t ht ∘ L) G Q :=
    hi.comp (measurable_pi_apply (⟨t,ht⟩ : Ioi (0:ℝ))) measurable_id
  obtain ⟨Y,hy,he,hp⟩ := airySheet_invariance σ hσ (sub_pos.mpr ht)
    ((measurable_slab ht).comp hm) (slab_law h hl ht) hg hd ha hind
  refine ⟨Y,hy,he,?_⟩
  filter_upwards [hp] with ω hw d x
  have hx := evolve_sheet (landscapeValue_eq (L ω) ht) (hw d).1
  exact ((hw d).2 x).trans (congrArg₂ (· - ·) (hx x).symm (hx 0).symm)

end
end StationaryHorizon
