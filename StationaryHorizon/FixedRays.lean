import StationaryHorizon.Classification
import StationaryHorizon.FiniteAgreement

open Set Filter MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField} {g : LandscapeField}
    {p : SpaceTimePoint} {d : ℝ}

def HasOuterRays (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) :=
  ∃ f k, DirectedRay g p d f ∧ DirectedRay g p d k ∧
    ∀ l, DirectedRay g p d l → ∀ t ≥ p.2, f t ≤ l t ∧ l t ≤ k t

theorem RayEvent.has_outer (h : RayEvent g) (p : SpaceTimePoint) (d : ℝ) :
    HasOuterRays g p d := ⟨_,_,h.outer_rays p d⟩

/-- Theorem 4.1(i). For a prescribed start the set is exactly the
exceptional set and is therefore countable. -/
theorem fixed_point_rays (hp : IsDirectedLandscapeLaw P) (p : SpaceTimePoint) :
    ∀ᵐ g ∂P.toMeasure, (∀ d, HasOuterRays g p d) ∧
      {d | ¬ UniqueDirection g p d} = {d | Exceptional (landscapeValue g) d} ∧
      {d | ¬ UniqueDirection g p d}.Countable := by
  filter_upwards [ordered_event hp,fixed_no_fork hp p] with g h hn
  have he : {d | ¬ UniqueDirection g p d} = {d | Exceptional (landscapeValue g) d} := by
    ext d
    exact ⟨fun hu => by_contra fun hd => hu (h.regular_unique hd hn),
      fun hd hu => h.regular_of_unique hu hd⟩
  exact ⟨h.has_outer p,he,he.symm ▸ h.exceptional_countable⟩

/-- Theorem 4.1(ii),(iv). The event for the full coalescence statement
may depend on the direction. -/
theorem fixed_direction_rays (hp : IsDirectedLandscapeLaw P) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, (∀ p, HasOuterRays g p d) ∧ AllCoalesce g d := by
  filter_upwards [ordered_event hp,nonexceptional_ae hp d] with g h hd
  exact ⟨fun p => h.has_outer p d,h.regular_all hd⟩

theorem fixed_point_direction (hp : IsDirectedLandscapeLaw P) (p : SpaceTimePoint) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, UniqueDirection g p d := by
  filter_upwards [ordered_event hp,nonexceptional_ae hp d,fixed_no_fork hp p] with g h hd hn
  exact h.regular_unique hd hn

end StationaryHorizon
