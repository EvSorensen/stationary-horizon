import StationaryHorizon.LineEscape
import StationaryHorizon.RaySpeed

open Set Filter MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField} {g : LandscapeField} {p : SpaceTimePoint}
    {r t : ℝ}

/-- At any later observation time the ray must still escape. Restart at
the intermediate level and compare with a direction-zero ray. -/
theorem LineEscape.later (he : LineEscape g r) (h : BusemannEvent g)
    (hp : p.2 < r) (ht : r < t) (σ S : BusemannSide) :
    Tendsto (fun d => signedRay g d σ S p t) atTop atTop ∧
    Tendsto (fun d => signedRay g d σ S p t) atBot atBot := by
  obtain ⟨hu,hl⟩ := he.ray h hp σ S
  obtain ⟨ha,hb⟩ := h.start_escape 0 .right S ht
  constructor
  · refine tendsto_atTop_mono' atTop ?_ (ha.comp hu)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    rw [h.ray_restart d σ S hp.le ht]
    exact h.ray_order S (p := (signedRay g d σ S p r,r)) ht (.inl hd)
  · refine tendsto_atBot_mono' atBot ?_ (hb.comp hl)
    filter_upwards [eventually_lt_atBot (0:ℝ)] with d hd
    rw [h.ray_restart d σ S hp.le ht]
    exact h.ray_order S (p := (signedRay g d σ S p r,r)) ht (.inl hd)

/-- The additional direction limits in Lemma 5.16. -/
theorem all_direction_limits (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ (p : SpaceTimePoint) (t : ℝ), p.2 < t → ∀ σ S,
      Tendsto (fun d => signedRay g d σ S p t) atTop atTop ∧
      Tendsto (fun d => signedRay g d σ S p t) atBot atBot := by
  filter_upwards [busemann_event hp,ae_all_iff.mpr fun r : ℚ => line_escape hp r] with g h hr
  intro p t hpt σ S
  obtain ⟨r,hl,hu⟩ := exists_rat_btwn hpt
  exact (hr r).later h hl hu σ S

theorem RayEvent.exceptional_line (h : RayEvent g) (t : ℝ) :
    {d | ∃ x, d ∈ directionJumps g (x,t) (0,t)} = {d | Exceptional (landscapeValue g) d} := by
  ext d
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,hx⟩
  · intro hd
    obtain ⟨x,hx⟩ := (((h.tails d).mp hd t).1.eventually
      (eventually_gt_atTop (directionGap g t d 0))).exists
    exact ⟨x,(h.jump_iff 0 x t).mpr hx.ne⟩

end StationaryHorizon
