import StationaryHorizon.WindowTransfer
import StationaryHorizon.RecordNeighborhood
import StationaryHorizon.BrownianMeeting

open MeasureTheory PathLaws.DL.Draft
open scoped NNReal

namespace StationaryHorizon

/-- Exclude the simultaneous records on a countable family of windows.
The argument permits either of the second pair of inputs in the left sum. -/
theorem record_avoidance : RecordAvoidance := by
  intro μ ν hμ hν d _ h k
  have hw : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi ν),
      ∀ r s : ℚ, ∀ j : Bool, 0 < (s:ℝ).toNNReal →
        ¬ WindowRecord (readWindow r (s:ℝ).toNNReal (p.1 0))
          (readWindow r (s:ℝ).toNNReal (p.1 1))
          (readWindow r (s:ℝ).toNNReal (p.2 0))
          (readWindow r (s:ℝ).toNNReal (p.2 (if j then 1 else 0))) := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ae_all_iff.mpr fun j => ?_
    by_cases hs : 0 < (s:ℝ).toNNReal
    · exact (h.fixed_window k r hs j).mono fun _ hp _ => hp
    exact .of_forall fun _ hp => (hs hp).elim
  filter_upwards [hw] with p hp
  intro x hr hl hk
  rcases hk with hk|hk
  · obtain ⟨r,s,hs,he⟩ := record_neighborhood hr hl hk
    exact hp r s false hs he
  · obtain ⟨r,s,hs,he⟩ := record_neighborhood hr hl hk
    exact hp r s true hs he

theorem rational_crossings {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, FiniteCrossings g := by
  filter_upwards [record_avoidance.sites hp,escape_event hp,
    (flip_preserving hp).quasiMeasurePreserving.ae (escape_event hp)] with g hc he hf
  exact hc.crossings he hf

/-- Lemma B.10, simultaneously for all compact endpoint sets. -/
theorem geodesic_meeting {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, MeetingBound g :=
  record_avoidance.meeting hp

end StationaryHorizon
