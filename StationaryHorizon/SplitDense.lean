import StationaryHorizon.SplitSegment

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

def SplitSet (g : LandscapeField) :=
  {p : SpaceTimePoint | ∃ d, Exceptional (landscapeValue g) d ∧ SplitAt g p d}

variable {g : LandscapeField} {P : ProbabilityMeasure LandscapeField}

/-- Apply Lemma 8.15 to a short initial piece of a signed ray. No
approximation by paths with rational endpoints is needed. -/
theorem EscapeEvent.dense_side (h : EscapeEvent g) (S : BusemannSide) :
    Dense {p : SpaceTimePoint | ∃ d, SideSplit g p d S} := by
  intro p
  apply mem_closure_iff.mpr
  intro U hu hp
  let f := signedRay g 0 .left S p
  have hf : CalibratedRay g 0 .left p f := h.signed_calibrated 0 .left S p
  have hc : Tendsto f (𝓝[≥] p.2) (𝓝 (f p.2)) :=
    (hf.continuous h.toBusemannEvent).continuousWithinAt (show p.2 ∈ Ici p.2 from le_refl p.2)
  have ht : Tendsto (fun t => (f t,t)) (𝓝[≥] p.2) (𝓝 p) := by
    have hh := hc.prodMk_nhds (show Tendsto id (𝓝[≥] p.2) (𝓝 p.2) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    rwa [hf.1,Prod.eta] at hh
  obtain ⟨u,hpu,hw⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (ht (hu.mem_nhds hp))
  have he : ExtremeSegment g p S f u :=
    ⟨hf.1,fun _ hv => (h.consistent 0 .left S (p := p) hv.1 hv.2).1⟩
  obtain ⟨d,_,t,ht',hd⟩ := (h.split_segment hpu he).exists
  exact ⟨(f t,t),hw ht',d,hd⟩

theorem split_dense (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, Dense (SplitSet g) := by
  filter_upwards [escape_event hp] with g h
  apply (h.dense_side .left).mono
  rintro p ⟨d,hd⟩
  exact ⟨d,hd.exceptional,hd.split h.toRayEvent⟩

end StationaryHorizon
