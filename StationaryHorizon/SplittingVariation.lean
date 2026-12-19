import StationaryHorizon.VariationSide
import StationaryHorizon.VariationTails
import StationaryHorizon.RecordAvoidance

open MeasureTheory PathLaws.DL.Draft Set

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

/-- Theorem 8.2. The same event works for all times and directions. -/
theorem splitting_variation (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ s d : ℝ,
      let D := VariationSet (directionGap g s d)
      let A := {x | SplitAt g (x,s) d}
      Monotone (directionGap g s d) ∧
      D = {x | SideSplit g (x,s) d .left} ∪ {x | SideSplit g (x,s) d .right} ∧
      D ⊆ A ∧ (A \ D).Countable ∧
      ∀ x ∈ A \ D, ImmediateSplit g (x,s) d .left ∧ ImmediateSplit g (x,s) d .right := by
  filter_upwards [ordered_event hp,rational_crossings hp] with g h hf
  intro s d D A
  refine ⟨h.gap_mono s d,hf.variation_eq h s d,?_,h.countable_extra s d,
    fun _ hx => h.split_extra hx.1 hx.2⟩
  intro x hx
  exact (hf.variation_side h hx).elim (fun he => he.split h.toRayEvent)
    (fun he => he.split h.toRayEvent)

/-- Theorem 2.10(iv). -/
theorem split_unbounded (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ s d : ℝ, Exceptional (landscapeValue g) d → ∀ x : ℝ,
      (∃ a < x, SplitAt g (a,s) d) ∧ (∃ b > x, SplitAt g (b,s) d) := by
  filter_upwards [ray_event hp,splitting_variation hp] with g h hf
  intro s d hd x
  obtain ⟨hp',hn⟩ := (h.tails d).mp hd s
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := variation_tails (h.gap_mono s d) hp' hn x
  have hs := (hf s d).2.2.1
  exact ⟨⟨a,ha',hs ha⟩,⟨b,hb',hs hb⟩⟩

end StationaryHorizon
