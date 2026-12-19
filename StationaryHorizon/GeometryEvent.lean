import StationaryHorizon.RecordAvoidance
import StationaryHorizon.FiniteSlice
import StationaryHorizon.SignedDrift
import StationaryHorizon.JumpDescription
import StationaryHorizon.NoFork

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

/-- A single full-probability event with the inputs of Lemma 5.16.
The regularity, coalescence and signed cocycle results apply on the
ordered event. The escape event supplies the two limits in direction. -/
structure GeometryEvent (g : LandscapeField) : Prop extends OrderedEvent g, EscapeEvent g where
  crossing : FiniteCrossings g
  meetingBound : MeetingBound g
  overlap : ApproximantOverlap g
  slices : ∀ {s t u : ℝ}, s < t → t < u → ∀ K : Set ℝ, IsCompact K → (sliceValues g s t u K).Finite
  drift : ∀ (d : ℝ) (σ : BusemannSide) (t : ℝ),
    let f := fun x : ℝ => busemann (landscapeValue g) d σ (x,t) (0,t) / x
    Tendsto f atTop (𝓝 (2*d)) ∧ Tendsto f atBot (𝓝 (2*d))
  exceptionalLines : ∀ t : ℝ,
    let S := {d | ∃ x, d ∈ directionJumps g (x,t) (0,t)}
    S.Countable ∧ S.Infinite ∧ Dense S ∧ ∀ q : ℚ, (q:ℝ) ∉ S

theorem geometry_event {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, GeometryEvent g := by
  filter_upwards [ordered_event hp,escape_event hp,rational_crossings hp,
    signed_drift hp,exceptional_description hp] with g h he hc hd hj
  have hm := hc.meeting_bound h.toBusemannEvent
  have ho : ApproximantOverlap g := hm.approximants h.toBusemannEvent
  refine { toOrderedEvent := h
           limits := he.limits
           crossing := hc
           meetingBound := hm
           overlap := ho
           slices := fun hst htu _ hk => finite_slice h.toBusemannEvent ho hst htu hk
           drift := hd
           exceptionalLines := ?_ }
  intro t
  rw [h.exceptional_line]
  exact hj

end StationaryHorizon
