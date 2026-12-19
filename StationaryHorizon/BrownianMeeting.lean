import StationaryHorizon.ProfileSites
import StationaryHorizon.IncidentHorizons
import StationaryHorizon.MeetingReduction

open MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

theorem RecordAvoidance.sites (h : RecordAvoidance) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, FiniteSites g := by
  unfold FiniteSites
  refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun R => ae_all_iff.mpr fun n => ?_
  by_cases hn : 0 < n
  · obtain ⟨G,H,mg,mh,hg,hh,hi,he⟩ := incident_horizons hp t
    let d : Fin 2 → ℝ := ![-(n:ℝ),n]
    have hd : StrictMono d := by
      intro i j hij
      have hi' : i = 0 := by omega
      have hj : j = 1 := by omega
      rw [hi',hj]
      exact neg_lt_self (show 0 < (n:ℝ) by positivity)
    filter_upwards [he,h.horizon_pair hg hh hi mg mh hd R] with g eq hs
    intro _
    rw [(eq (-(n:ℝ))).1,(eq (-(n:ℝ))).2,(eq n).1,(eq n).2]
    exact hs
  exact .of_forall fun _ hx => (hn hx).elim

/-- Reduction of the almost sure meeting property to an estimate
involving only four independent two-sided Brownian paths. -/
theorem RecordAvoidance.meeting (h : RecordAvoidance) (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, MeetingBound g := by
  filter_upwards [h.sites hp,escape_event hp,
    (flip_preserving hp).quasiMeasurePreserving.ae (escape_event hp)] with g hc he hf
  exact (hc.crossings he hf).meeting_bound he.toBusemannEvent

end StationaryHorizon
