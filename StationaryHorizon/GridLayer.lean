import StationaryHorizon.GridBurke

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

abbrev GridInput := GridWeights × GridRow

abbrev gridInputLaw (ρ : ℝ) := (iidGrid ℕ (expGrid 1)).prod (expGrid ρ)

def gridLayer (p : GridInput) : ℕ → GridInput
  | 0 => p
  | n+1 => gridApply (n+1) (Prod.swap ∘ gridTransform ∘ Prod.swap) (gridLayer p n)

theorem grid_layer_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (n : ℕ) :
    MeasurePreserving (fun p => gridLayer p n) (gridInputLaw ρ) (gridInputLaw ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have h := Measure.measurePreserving_swap.comp
    ((exp_burke_pair hp ht).comp Measure.measurePreserving_swap)
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (grid_apply_law (n+1) h).comp ih

theorem grid_layer_future (p : GridInput) (n j : ℕ) (hj : n < j) :
    (gridLayer p n).1 j = p.1 j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gridLayer,gridApply,Function.update_of_ne hj.ne']
    exact ih (by omega)

theorem grid_layer_departures (p : GridInput) {h : GridRow} (he : gridDiff h = p.2)
    (n : ℕ) : (gridLayer p n).2 = rowDepartures p.1 h n := by
  induction n with
  | zero => exact he.symm
  | succ n ih =>
    change gridD ((gridLayer p n).1 (n+1)) (gridLayer p n).2 = _
    rw [grid_layer_future _ _ _ (by omega),ih,rowDepartures]

theorem grid_layer_pair {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (n : ℕ) :
    MeasurePreserving (fun p : GridInput => ((gridLayer p n).2,p.1 (n+1)))
      (gridInputLaw ρ) (gridPairLaw ρ 1) := by
  have := isProbabilityMeasure_expMeasure hp
  have he : MeasurePreserving (fun p : GridInput => (p.2,p.1 (n+1)))
      (gridInputLaw ρ) (gridPairLaw ρ 1) :=
    Measure.measurePreserving_swap.comp
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => expGrid 1) (n+1)).prod
        (MeasurePreserving.id (expGrid ρ)))
  convert he.comp (grid_layer_law hp ht n) using 1
  funext p
  exact Prod.ext rfl (grid_layer_future p n (n+1) (by omega)).symm

theorem grid_layer_stable {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) :
    ∀ᵐ p ∂gridInputLaw ρ, ∀ n : ℕ, GridStable (p.1 (n+1)) (gridLayer p n).2 := by
  have := isProbabilityMeasure_expMeasure hp
  apply ae_all_iff.mpr
  intro n
  have hI := (show MeasurePreserving Prod.fst (gridPairLaw ρ 1) (expGrid ρ) from
    measurePreserving_fst).comp (grid_layer_pair hp ht n)
  have hW := (show MeasurePreserving Prod.snd (gridPairLaw ρ 1) (expGrid 1) from
    measurePreserving_snd).comp (grid_layer_pair hp ht n)
  filter_upwards [hI.quasiMeasurePreserving.ae (exp_grid_mean hp),
    hW.quasiMeasurePreserving.ae (exp_grid_mean one_pos)] with p hi hw
  exact grid_stable_of_mean hp ht hi hw

end

end StationaryHorizon
