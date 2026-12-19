import StationaryHorizon.GridTriple
import StationaryHorizon.GridProfiles

open ProbabilityTheory MeasureTheory MeasureTheory.Measure

namespace StationaryHorizon

variable {n : ℕ} {r : Fin n → ℝ}

theorem gridProfile_marginal (hp : ∀ i, 0 < r i) (hr : StrictAnti r) (j : Fin n) :
    MeasurePreserving (fun q : ExpRows n => q j) (gridProfileLaw r) (expGrid (r j)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let a : Fin n → ℝ := fun i => r i.succ
    have ha : ∀ i, 0 < a i := fun i => hp i.succ
    have hu : StrictAnti a := fun _ _ h => hr (Fin.succ_lt_succ_iff.mpr h)
    have := isProbabilityMeasure_expMeasure (hp 0)
    have := gridProfile_prob ha
    have hh := gridCons_law hp
    refine ⟨measurable_pi_apply _,?_⟩
    rw [← hh.map_eq, Measure.map_map (measurable_pi_apply j) hh.measurable]
    cases j using Fin.cases with
    | zero =>
      have h : MeasurePreserving Prod.fst ((expGrid (r 0)).prod (gridProfileLaw a))
          (expGrid (r 0)) := measurePreserving_fst
      exact h.map_eq
    | succ j =>
      have := isProbabilityMeasure_expMeasure (hp j.succ)
      have he := (MeasurePreserving.id (expGrid (r 0))).prod (ih ha hu j)
      exact ((exp_departure (hp j.succ) (hr (Fin.succ_pos j))).comp he).map_eq

theorem gridProfile_interchange {τ : ℝ} (hp : ∀ i, 0 < r i) (hr : StrictAnti r)
    {α : ℝ} (ha : ∀ i, r i < α) (hu : 0 < α) (ht : α < τ) :
    ∀ᵐ p : GridRow × GridRow × ExpRows n
        ∂(expGrid τ).prod ((expGrid α).prod (gridProfileLaw r)),
      gridUpdate (p.1,gridCons p.2) =
        gridCons ((crossHead p).1,gridUpdate (crossHead p).2) := by
  have := isProbabilityMeasure_expMeasure hu
  have := isProbabilityMeasure_expMeasure (hu.trans ht)
  have := gridProfile_prob hp
  have he (i : Fin n) :
      ∀ᵐ p : GridRow × GridRow × ExpRows n
          ∂(expGrid τ).prod ((expGrid α).prod (gridProfileLaw r)),
        gridD p.1 (gridD p.2.1 (p.2.2 i)) =
          gridD (gridD p.1 p.2.1) (gridD (gridR p.1 p.2.1) (p.2.2 i)) := by
    have := isProbabilityMeasure_expMeasure (hp i)
    have hh := (MeasurePreserving.id (expGrid τ)).prod
      ((MeasurePreserving.id (expGrid α)).prod (gridProfile_marginal hp hr i))
    exact hh.quasiMeasurePreserving.ae (exp_interchange (hp i) (ha i) ht)
  filter_upwards [ae_all_iff.mpr he] with p h
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

end StationaryHorizon
