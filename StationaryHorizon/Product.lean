module

public import StationaryHorizon.Multiline
public import StationaryHorizon.Marginal
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws.Queues

namespace StationaryHorizon

/-- The pointwise queue preserves the product of the two input laws. -/
theorem Burke.preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B Z : Ω → PinnedPath}
    (h : Burke P B Z) (hi : IndepFun B Z P) :
    MeasurePreserving queue ((P.map B).prod (P.map Z)) ((P.map B).prod (P.map Z)) := by
  have hm := h.pinned_law.aemeasurable_snd
  refine ⟨measurable_queue, ?_⟩
  rw [← hi.map_prod_eq_prod_map_map hm.fst hm.snd,
    AEMeasurable.map_map_of_aemeasurable measurable_queue.aemeasurable hm]
  exact h.pinned_law.map_eq

/-- The successive residuals drive a product-preserving update on all
departure lines. This uses only the two-line product laws. -/
theorem multiline_preserving (n : ℕ) (ρ : Measure PinnedPath) [IsProbabilityMeasure ρ]
    (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i, MeasurePreserving queue (ρ.prod (μ i)) (ρ.prod (μ i))) :
    MeasurePreserving (fun p : PinnedPath × (Fin n → PinnedPath) => multiline n p.1 p.2)
      (ρ.prod (Measure.pi μ)) (Measure.pi μ) := by
  induction n with
  | zero => exact measurePreserving_snd
  | succ n ih =>
    let τ := Measure.pi (fun i : Fin n => μ i.succ)
    have head : MeasurePreserving (fun p : Fin (n+1) → PinnedPath =>
        (p 0, fun i : Fin n => p i.succ)) (Measure.pi μ) ((μ 0).prod τ) := by
      simpa only [τ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail_def, Fin.succAbove_zero] using
        measurePreserving_piFinSuccAbove μ 0
    have split := (measurePreserving_prodAssoc ρ (μ 0) τ).symm.comp
      ((MeasurePreserving.id ρ).prod head)
    have update := ((hp 0).prod (MeasurePreserving.id τ)).comp split
    have swap := (measurePreserving_prodAssoc (μ 0) ρ τ).comp
      ((measurePreserving_swap (μ := ρ) (ν := μ 0)).prod (MeasurePreserving.id τ))
    have tail := ih (fun i => μ i.succ) (fun i => hp i.succ)
    have step := ((MeasurePreserving.id (μ 0)).prod tail).comp (swap.comp update)
    have join : MeasurePreserving
        (fun p : PinnedPath × (Fin n → PinnedPath) =>
          Fin.cons (α := fun _ => PinnedPath) p.1 p.2) ((μ 0).prod τ) (Measure.pi μ) := by
      convert (measurePreserving_piFinSuccAbove μ 0).symm using 1
      · funext p
        change Fin.cons (α := fun _ => PinnedPath) p.1 p.2 =
          Fin.insertNth (α := fun _ => PinnedPath) 0 p.1 p.2
        simp only [Fin.insertNth_zero, cast_eq]
      · simp only [τ, Fin.succAbove_zero]
    convert join.comp step using 1
    funext p i
    cases i using Fin.cases <;> rfl

end StationaryHorizon
