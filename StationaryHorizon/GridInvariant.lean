import StationaryHorizon.GridMarginals

open ProbabilityTheory MeasureTheory MeasureTheory.Measure

namespace StationaryHorizon

variable {n : ℕ} {r : Fin n → ℝ} {τ : ℝ}

/-- Theorem C.7, allowing a common service rate above all the input rates.
The induction updates the remaining profiles with the residual service
row, independent of the first departure row by the two-output Burke law. -/
theorem gridProfile_preserving (hp : ∀ i, 0 < r i) (hr : StrictAnti r)
    (hu : 0 < τ) (ht : ∀ i, r i < τ) :
    MeasurePreserving gridUpdate ((expGrid τ).prod (gridProfileLaw r))
      (gridProfileLaw r) := by
  have := isProbabilityMeasure_expMeasure hu
  induction n with
  | zero =>
    have he : gridUpdate (n := 0) = Prod.snd := by
      funext p i
      exact Fin.elim0 i
    rw [he]
    exact measurePreserving_snd
  | succ n ih =>
    let a : Fin n → ℝ := fun i => r i.succ
    have ha : ∀ i, 0 < a i := fun i => hp i.succ
    have hl : ∀ i, a i < r 0 := fun i => hr (Fin.succ_pos i)
    have hs : StrictAnti a := fun _ _ h => hr (Fin.succ_lt_succ_iff.mpr h)
    have := isProbabilityMeasure_expMeasure (hp 0)
    have := gridProfile_prob ha
    have := gridProfile_prob hp
    have join := gridCons_law hp
    have input := (MeasurePreserving.id (expGrid τ)).prod join
    have hc := exp_cross_head (hp 0) (ht 0) (gridProfileLaw a)
    have tail := (MeasurePreserving.id (expGrid (r 0))).prod
      (ih ha hs (fun i => ht i.succ))
    have output := join.comp (tail.comp hc)
    refine ⟨gridUpdate_measurable,?_⟩
    rw [← input.map_eq, Measure.map_map gridUpdate_measurable input.measurable]
    exact (Measure.map_congr (gridProfile_interchange ha hs hl (hp 0) (ht 0))).trans
      output.map_eq

theorem exp_profile_invariant (hp : ∀ i, 0 < r i) (hr : StrictAnti r)
    (ht : ∀ i, r i < 1) :
    MeasurePreserving gridUpdate ((expGrid 1).prod (gridProfileLaw r))
      (gridProfileLaw r) :=
  gridProfile_preserving hp hr zero_lt_one ht

end StationaryHorizon
