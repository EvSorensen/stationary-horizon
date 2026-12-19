import StationaryHorizon.GridLayer
import StationaryHorizon.GridCorner

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

theorem grid_state_no_tie {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (m : ℤ) :
    ∀ᵐ p ∂gridStateLaw ρ 1, p.1 m ≠ p.2.1 := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have hs : MeasurableSet {p : GridState | p.1 m ≠ p.2.1} :=
    (measurableSet_eq_fun ((measurable_pi_apply m).comp measurable_fst)
      measurable_snd.fst).compl
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  refine .of_forall fun I => ?_
  have hne : NullSingletonClass (expMeasure (1-ρ)) := by
    change NullSingletonClass ((volume : Measure ℝ).withDensity (exponentialPDF (1-ρ)))
    infer_instance
  have hm : MeasurePreserving Prod.fst ((expMeasure (1-ρ)).prod (expGrid 1))
      (expMeasure (1-ρ)) := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae (Measure.ae_ne _ (I m))] with p he
  exact he.symm

theorem grid_layer_no_tie {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) :
    ∀ᵐ p ∂gridInputLaw ρ, ∀ (n : ℕ) (m : ℤ), (gridLayer p n).2 m ≠
      gridS (p.1 (n+1)) (gridLayer p n).2 (m-1) := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  have hl := (exp_burke_cut hp ht (m-1)).comp (grid_layer_pair hp ht n)
  filter_upwards [hl.quasiMeasurePreserving.ae (grid_state_no_tie hp ht m)] with p h
  simpa only [Function.comp_apply,gridAtCut,latticeCut,
    ite_eq_right (show ¬ m ≤ m-1 by omega)] using h

structure GridRegular (Y : GridWeights) (h : GridRow) : Prop where
  attained : GridAttained Y h
  corner : GridRecursion Y (gridHeight Y h)
  strict : ∀ (n : ℕ) (m : ℤ), gridHeight Y h n m ≠ gridHeight Y h (n+1) (m-1)

/-- All sites simultaneously, with every choice of additive constant
for the boundary potential. -/
theorem grid_regular_ae {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) :
    ∀ᵐ p ∂gridInputLaw ρ, ∀ h : GridRow, gridDiff h = p.2 → GridRegular p.1 h := by
  filter_upwards [grid_layer_stable hp ht,grid_layer_no_tie hp ht] with p hs htie
  intro h he
  have hst (n : ℕ) : GridStable (p.1 (n+1)) (rowDepartures p.1 h n) := by
    rw [← grid_layer_departures p he]
    exact hs n
  have ha := grid_attained hst
  refine ⟨ha,grid_recursion hst,fun n m => grid_no_tie ha.finite ?_⟩
  rw [← grid_layer_departures p he]
  exact htie n m

end StationaryHorizon
