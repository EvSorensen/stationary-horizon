import StationaryHorizon.MaxesLimit
import StationaryHorizon.RayMeeting

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {x s t : ℝ} {p : SpaceTimePoint}

/-- Equation (371). The two one-sided limits do not depend on
the choice of the extreme along the approximating sequence. -/
theorem OrderedEvent.start_limits (h : OrderedEvent g) (d : ℝ) (σ S : BusemannSide)
    (x : ℝ) (hst : s < t) :
    Tendsto (fun w => signedRay g d σ S (w,s) t) (𝓝[<] x)
      (𝓝 (signedRay g d σ .left (x,s) t)) ∧
    Tendsto (fun w => signedRay g d σ S (w,s) t) (𝓝[>] x)
      (𝓝 (signedRay g d σ .right (x,s) t)) := by
  have hm (w : ℝ) := (h.extreme d σ S (p := (w,s)) hst).1
  have hc : Continuous (fun w : ℝ => (w,s)) := by fun_prop
  constructor
  · refine h.maxes_tendsto (p := (x,s)) hst (hc.continuousWithinAt)
      (.of_forall hm) (isClosed_Iic (a := signedRay g d σ .left (x,s) t)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w < x := hw
      exact ((h.meeting (h.signed_calibrated d σ S (w,s))
        (h.signed_calibrated d σ .left (x,s)) hw' hst).1)
    · intro w hw hw'
      exact le_antisymm hw' ((h.extreme d σ .left (p := (x,s)) hst).2 w hw)
  · refine h.maxes_tendsto (p := (x,s)) hst (hc.continuousWithinAt)
      (.of_forall hm) (isClosed_Ici (a := signedRay g d σ .right (x,s) t)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : x < w := hw
      exact ((h.meeting (h.signed_calibrated d σ .right (x,s))
        (h.signed_calibrated d σ S (w,s)) hw' hst).1)
    · intro w hw hw'
      exact le_antisymm ((h.extreme d σ .right (p := (x,s)) hst).2 w hw) hw'

/-- Equation (372), with both starting coordinates varying. -/
theorem BusemannEvent.start_continuous (h : BusemannEvent g) (d : ℝ)
    (σ S : BusemannSide) (hp : p.2 < t)
    (he : signedRay g d σ .left p t = signedRay g d σ .right p t) :
    Tendsto (fun q => signedRay g d σ S q t) (𝓝 p) (𝓝 (signedRay g d σ .left p t)) := by
  refine h.maxes_tendsto (d := d) (σ := σ) hp tendsto_id ?_
    isClosed_univ (.of_forall fun _ => mem_univ _) ?_
  · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact (h.extreme d σ S (p := q) hq).1
  · intro w hw _
    refine le_antisymm ?_ ((h.extreme d σ .left hp).2 _ hw)
    rw [he]
    exact (h.extreme d σ .right hp).2 _ hw

end StationaryHorizon
