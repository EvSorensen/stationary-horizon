import StationaryHorizon.StartLimits

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {a b s t : ℝ}

/-- Lemma 6.7, also allowing arbitrary initial times and either selection
on the rational starts. -/
theorem OrderedEvent.gap_fork (h : OrderedEvent g) (d : ℝ) (σ S : BusemannSide)
    (hst : s < t) (_hab : a < b)
    (hg : ∀ q : ℚ, signedRay g d σ S (q,s) t ∉ Ioo a b) :
    ∃ x : ℝ, signedRay g d σ .left (x,s) t ≤ a ∧ b ≤ signedRay g d σ .right (x,s) t := by
  let F := fun x : ℝ => signedRay g d σ S (x,s) t
  have hm : Monotone F := fun _ _ => h.start_order d σ S hst
  let A := {x : ℝ | F x ≤ a}
  obtain ⟨hp,hn⟩ := h.start_escape d σ S hst
  have ha : A.Nonempty := (hn.eventually (eventually_le_atBot a)).exists
  obtain ⟨y,hy⟩ := (hp.eventually (eventually_gt_atTop a)).exists
  have hb : BddAbove A := ⟨y,fun w hw =>
    le_of_not_gt fun hwy => hy.not_ge ((hm hwy.le).trans hw)⟩
  let x := sSup A
  obtain ⟨hl,hr⟩ := h.start_limits d σ S x hst
  refine ⟨x,le_of_tendsto hl ?_,ge_of_tendsto hr ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨z,hz,hwz⟩ := exists_lt_of_lt_csSup ha (show w < sSup A from hw)
    exact (hm hwz.le).trans hz
  · filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨q,hq,hqw⟩ := exists_rat_btwn (show x < w from hw)
    have hq' : a < F q := lt_of_not_ge fun he => hq.not_ge (le_csSup hb he)
    exact (le_of_not_gt fun he => hg q ⟨hq',he⟩).trans (hm hqw.le)

end StationaryHorizon
