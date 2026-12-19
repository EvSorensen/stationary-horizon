import StationaryHorizon.Sweep
import StationaryHorizon.Product

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ}

theorem split_lines (μ : Fin (n+1) → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun p : Lines (n+1) => (p 0,dropFirst p))
      (Measure.pi μ) ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ))) := by
  change MeasurePreserving (fun p : Fin (n+1) → PinnedPath => (p 0,fun i : Fin n => p i.succ))
    (Measure.pi μ) ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)))
  simpa only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail_def, Fin.succAbove_zero] using
    measurePreserving_piFinSuccAbove μ 0

theorem join_lines (μ : Fin (n+1) → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun p : PinnedPath × Lines n =>
      Fin.cons (α := fun _ => PinnedPath) p.1 p.2)
      ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ))) (Measure.pi μ) := by
  convert (measurePreserving_piFinSuccAbove μ 0).symm using 1
  · funext p
    change Fin.cons (α := fun _ => PinnedPath) p.1 p.2 =
      Fin.insertNth (α := fun _ => PinnedPath) 0 p.1 p.2
    simp only [Fin.insertNth_zero,cast_eq]
  · simp only [Fin.succAbove_zero]

/-- The final residual remains independent of all departure lines. -/
theorem sweep_preserving (ρ : Measure PinnedPath) [IsProbabilityMeasure ρ]
    (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i, MeasurePreserving queue (ρ.prod (μ i)) (ρ.prod (μ i))) :
    MeasurePreserving sweep (ρ.prod (Measure.pi μ)) (ρ.prod (Measure.pi μ)) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    let τ := Measure.pi (fun i : Fin n => μ i.succ)
    have split := (measurePreserving_prodAssoc ρ (μ 0) τ).symm.comp
      ((MeasurePreserving.id ρ).prod (split_lines μ))
    have step := ((hp 0).prod (MeasurePreserving.id τ)).comp split
    have swap := (measurePreserving_prodAssoc (μ 0) ρ τ).comp
      ((measurePreserving_swap (μ := ρ) (ν := μ 0)).prod (MeasurePreserving.id τ))
    have tail := ih (fun i => μ i.succ) (fun i => hp i.succ)
    have run := ((MeasurePreserving.id (μ 0)).prod tail).comp (swap.comp step)
    have back := ((measurePreserving_swap (μ := μ 0) (ν := ρ)).prod
      (MeasurePreserving.id τ)).comp (measurePreserving_prodAssoc (μ 0) ρ τ).symm
    have join := ((MeasurePreserving.id ρ).prod (join_lines μ)).comp
      (measurePreserving_prodAssoc ρ (μ 0) τ)
    convert join.comp (back.comp run) using 1
    funext p
    apply Prod.ext
    · rfl
    · funext i
      cases i using Fin.cases <;> rfl

theorem triangle_preserving (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i j, i < j → MeasurePreserving queue ((μ i).prod (μ j)) ((μ i).prod (μ j))) :
    MeasurePreserving (triangleLines n) (Measure.pi μ) (Measure.pi μ) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    have step := sweep_preserving (μ 0) (fun i : Fin n => μ i.succ)
      (fun i => hp _ _ (Fin.succ_pos i))
    have tail := ih (fun i => μ i.succ) (fun i j hij => hp _ _ (Fin.succ_lt_succ_iff.mpr hij))
    have run := ((MeasurePreserving.id (μ 0)).prod tail).comp (step.comp (split_lines μ))
    convert (join_lines μ).comp run using 1
    funext p i
    cases i using Fin.cases <;> rfl

end
end StationaryHorizon
