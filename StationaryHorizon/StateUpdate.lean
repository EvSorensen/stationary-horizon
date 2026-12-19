import StationaryHorizon.Update
import StationaryHorizon.DirectionGrowth
import StationaryHorizon.Attractiveness
import StationaryHorizon.LandscapeSlab

open Filter Set PathLaws PathLaws.Queues PathLaws.DL PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ} {T : C(ℝ × ℝ, ℝ)}
    {g : YState}

theorem StateDrift.has_sheet_max {p : PinnedPath} {d : ℝ}
    (hp : StateDrift p.val d) (h : GlobalParabolicBound L C)
    (hc : SliceContinuous L s) (ht : s < t) (he : ∀ x y, L x s y t = T (x,y)) :
    HasSheetMax T p := by
  intro y
  obtain ⟨z,r,hz,hu⟩ := (h.evolve_continuous hp.admissible hc).2 t y ht
  have hr := EReal.coe_eq_coe_iff.mp hz
  refine ⟨z,fun x => ?_⟩
  simpa only [he,hr] using hu x (p x) le_rfl

theorem valid_update (g : YState) (h : GlobalParabolicBound L C)
    (hc : SliceContinuous L s) (hq : Quadrangle L)
    (ht : s < t) (he : ∀ x y, L x s y t = T (x,y)) :
    OrderedFamily T (yProfile g) := by
  have hm (d : ℝ) : HasSheetMax T (yProfile g d) :=
    StateDrift.has_sheet_max (g.property.2 d) h hc ht he
  refine ⟨?_,g.property.1.2,fun _ => hm _,fun _ => hm _⟩
  intro a b x y hab hxy
  simpa only [he] using hq s t ht a b x y hab hxy

/-- Lemma 3.1. On the global-bound event the default branch of the
measurable transition is never taken, for any state in Y. -/
theorem updateY_formula (g : YState) (h : GlobalParabolicBound L C)
    (hc : SliceContinuous L s) (hq : Quadrangle L)
    (ht : s < t) (he : ∀ x y, L x s y t = T (x,y)) (d y : ℝ) :
    (updateY (g,T)).val.val d y = evolve L (extendedPath (yProfile g d)) s t y -
      evolve L (extendedPath (yProfile g d)) s t 0 := by
  have hw := valid_update g h hc hq ht he
  have hv (u x : ℝ) : hw.output u x =
      evolve L (extendedPath (yProfile g u)) s t x -
      evolve L (extendedPath (yProfile g u)) s t 0 := by
    rw [evolve_sheet he (hw.attained u), evolve_sheet he (hw.attained u)]
    rfl
  have hr : rawUpdate (g,T) = ⟨hw.output,hw.output_cadlag g.val.property⟩ := by
    simp only [rawUpdate,dite_eq_left hw]
  have hy : InY (rawUpdate (g,T)) := by
    rw [hr]
    exact ⟨⟨fun _ => sub_self _,fun _ _ hab => hw.output_mono hab⟩,
      fun u => (g.property.2 u).evolved h hc ht (hv u)⟩
  simp only [updateY,dite_eq_left hy,hr]
  exact hv d y

end
end StationaryHorizon
