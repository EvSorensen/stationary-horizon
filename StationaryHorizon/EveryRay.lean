import StationaryHorizon.SeamOrder
import StationaryHorizon.SignedGeodesics
import StationaryHorizon.DirectionLimits

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {f : ℝ → ℝ}

/-- Theorem 2.5(i). Consider the slopes whose leftmost paths lie below f
at arbitrarily late times. Their supremum is finite by comparing at one
fixed time, and squeezing at infinity identifies it as the direction. -/
theorem RayEvent.direction_exists (h : RayEvent g) (hf : SemiGeodesic g p f)
    (hl : Tendsto (fun d => signedRay g d .right .left p (p.2+1)) atTop atTop)
    (hr : Tendsto (fun d => signedRay g d .right .right p (p.2+1)) atBot atBot) :
    ∃ d, DirectedRay g p d f := by
  let A := {d : ℝ | ∃ᶠ u in atTop, signedRay g d .right .left p u ≤ f u}
  have lower {d : ℝ} (hd : d ∈ A) {t : ℝ} (ht : p.2 ≤ t) :
      signedRay g d .right .left p t ≤ f t := by
    obtain ⟨u,hu,htu⟩ := (Frequently.and_eventually hd (eventually_gt_atTop t)).exists
    exact h.ray_vs_finite d .right .left (hf.2.mono Icc_subset_Ici_self) hf.1 hu ht htu
  have upper {d : ℝ} (hd : d ∉ A) {t : ℝ} (ht : p.2 ≤ t) :
      f t ≤ signedRay g d .right .right p t := by
    have hu : ∀ᶠ u in atTop, ¬ signedRay g d .right .left p u ≤ f u := not_frequently.mp hd
    obtain ⟨u,h₁,h₂⟩ := (hu.and (eventually_gt_atTop t)).exists
    have hp := ht.trans_lt h₂
    have h₃ : signedRay g d .right .left p u ≤ signedRay g d .right .right p u :=
      (h.extreme d .right .left hp).2 _ (h.extreme d .right .right hp).1
    exact h.ray_vs_finite d .right .right (hf.2.mono Icc_subset_Ici_self) hf.1
      ((lt_of_not_ge h₁).le.trans h₃) ht h₂
  have ht := (lt_add_one p.2).le
  obtain ⟨b,hb⟩ := (hr.eventually (eventually_lt_atBot (f (p.2+1)))).exists
  have hn : A.Nonempty := ⟨b,by_contra fun hw => hb.not_ge (upper hw ht)⟩
  obtain ⟨c,hc⟩ := eventually_atTop.mp (hl.eventually (eventually_gt_atTop (f (p.2+1))))
  have ha : BddAbove A := ⟨c,fun d hd => le_of_not_ge fun hw => (hc d hw).not_ge (lower hd ht)⟩
  refine ⟨sSup A,hf,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha'
    obtain ⟨d,hd,had⟩ := exists_lt_of_lt_csSup hn ha'
    have hv := (h.signed_geodesic d .right .left p).1.2
    filter_upwards [hv.eventually (lt_mem_nhds had),eventually_ge_atTop p.2,
      eventually_gt_atTop (0 : ℝ)] with t hv' ht' hp
    exact lt_of_lt_of_le hv' (div_le_div_of_nonneg_right (lower hd ht') hp.le)
  · intro b hb'
    obtain ⟨d,hd,hdb⟩ := exists_between hb'
    have hn' : d ∉ A := fun he => hd.not_ge (le_csSup ha he)
    have hv := (h.signed_geodesic d .right .right p).1.2
    filter_upwards [hv.eventually (gt_mem_nhds hdb),eventually_ge_atTop p.2,
      eventually_gt_atTop (0 : ℝ)] with t hv' ht' hp
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (upper hn' ht') hp.le) hv'

theorem all_rays_directed {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ p f, SemiGeodesic g p f → ∃ d, DirectedRay g p d f := by
  filter_upwards [ray_event hp,all_direction_limits hp] with g h he
  intro p f hf
  have ht := he p _ (lt_add_one p.2)
  exact h.direction_exists hf (ht .right .left).1 (ht .right .right).2

end StationaryHorizon
