import StationaryHorizon.GridBurke
import Mathlib.MeasureTheory.Constructions.Pi

open ProbabilityTheory MeasureTheory MeasureTheory.Measure

namespace StationaryHorizon

noncomputable section

abbrev ExpRows (n : ℕ) := Fin n → GridRow

variable {n : ℕ}

def gridUpdate (p : GridRow × ExpRows n) : ExpRows n :=
  fun i => gridD p.1 (p.2 i)

def gridCons (p : GridRow × ExpRows n) : ExpRows (n+1) :=
  Fin.cases p.1 (gridUpdate p)

/-- All the prefix queues in the definition of the distribution μ in C.7. -/
def gridProfiles : (n : ℕ) → ExpRows n → ExpRows n
  | 0, p => p
  | n+1, p => gridCons (p 0, gridProfiles n (fun j => p j.succ))

theorem gridUpdate_measurable : Measurable (gridUpdate (n := n)) :=
  Measurable.of_eval fun i =>
    gridD_measurable measurable_fst ((measurable_pi_apply i).comp measurable_snd)

theorem gridCons_measurable : Measurable (gridCons (n := n)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp gridUpdate_measurable

theorem gridProfiles_measurable (n : ℕ) : Measurable (gridProfiles n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have ht : Measurable (fun p : ExpRows (n+1) => fun j : Fin n => p j.succ) :=
      Measurable.of_eval fun j => measurable_pi_apply j.succ
    exact gridCons_measurable.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

def gridProfileLaw (r : Fin n → ℝ) :=
  (Measure.pi (fun j => expGrid (r j))).map (gridProfiles n)

theorem gridProfile_prob {r : Fin n → ℝ} (hp : ∀ j, 0 < r j) :
    IsProbabilityMeasure (gridProfileLaw r) := by
  have : ∀ i, IsProbabilityMeasure (expGrid (r i)) := by
    intro i
    have := isProbabilityMeasure_expMeasure (hp i)
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (gridProfiles_measurable n).aemeasurable).mpr
    inferInstance

theorem gridCons_law {r : Fin (n+1) → ℝ} (hp : ∀ j, 0 < r j) :
    MeasurePreserving gridCons
      ((expGrid (r 0)).prod (gridProfileLaw (fun i : Fin n => r i.succ)))
      (gridProfileLaw r) := by
  let μ := fun i => expGrid (r i)
  have : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    have := isProbabilityMeasure_expMeasure (hp i)
    unfold μ
    infer_instance
  let ν := Measure.pi (fun i : Fin n => μ i.succ)
  have head : MeasurePreserving (fun p : ExpRows (n+1) =>
      (p 0, fun i : Fin n => p i.succ)) (Measure.pi μ) ((μ 0).prod ν) := by
    simpa only [ν, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail_def, Fin.succAbove_zero] using
      measurePreserving_piFinSuccAbove μ 0
  have tail : MeasurePreserving (gridProfiles n) ν
      (gridProfileLaw (fun i : Fin n => r i.succ)) := ⟨gridProfiles_measurable _, rfl⟩
  have h := ((MeasurePreserving.id (μ 0)).prod tail).comp head
  refine ⟨gridCons_measurable,?_⟩
  change ((μ 0).prod _).map _ = _
  rw [← h.map_eq, Measure.map_map gridCons_measurable h.measurable]
  rfl

end

end StationaryHorizon
