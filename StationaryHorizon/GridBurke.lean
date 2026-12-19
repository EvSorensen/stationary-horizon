import StationaryHorizon.GridLawLimit
import StationaryHorizon.LatticeCut
import StationaryHorizon.GridMean

open ProbabilityTheory MeasureTheory Filter Topology

namespace StationaryHorizon

noncomputable section

abbrev GridPair := GridRow × GridRow
abbrev gridPairLaw (ρ τ : ℝ) := (expGrid ρ).prod (expGrid τ)

def gridTransform (q : GridPair) : GridPair := (gridD q.2 q.1, gridR q.2 q.1)

def gridAtCut (m : ℤ) (q : GridPair) : GridState := latticeCut m (q.1,0,q.2)

def gridRows (p : GridState) : GridPair := (p.1,p.2.2)

theorem gridTransform_measurable : Measurable gridTransform := by
  refine (gridD_measurable measurable_snd measurable_fst).prodMk ?_
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).min
    ((measurable_pi_apply (i-1)).comp (gridS_measurable measurable_snd measurable_fst))

theorem gridAtCut_measurable (m : ℤ) : Measurable (gridAtCut m) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    by_cases h : i ≤ m
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply i).comp gridTransform_measurable.fst
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply i).comp measurable_fst
  apply Measurable.prodMk
  · exact (measurable_pi_apply m).comp (gridS_measurable measurable_snd measurable_fst)
  apply Measurable.of_eval
  intro i
  by_cases h : i ≤ m
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply i).comp gridTransform_measurable.snd
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply i).comp measurable_snd

variable {ρ τ : ℝ}

theorem grid_rows_law (hp : 0 < ρ) (ht : ρ < τ) :
    MeasurePreserving gridRows (gridStateLaw ρ τ) (gridPairLaw ρ τ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  exact (MeasurePreserving.id (expGrid ρ)).prod measurePreserving_snd

/-- Lemma C.1 at a cut, retaining also the untouched future inputs
and all residual services up to the cut. -/
theorem exp_burke_cut (hp : 0 < ρ) (ht : ρ < τ) (m : ℤ) :
    MeasurePreserving (gridAtCut m) (gridPairLaw ρ τ) (gridStateLaw ρ τ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have h := grid_rows_law hp ht
  have hm := gridAtCut_measurable m
  have hl : MeasurePreserving (gridAtCut m ∘ gridRows) (gridStateLaw ρ τ)
      (gridStateLaw ρ τ) := by
    apply preserving_of_ae_limit (fun n => grid_scan_law hp ht m n) (hm.comp h.measurable)
    filter_upwards [exp_grid_stable hp ht] with p hs
    exact grid_scan_tendsto p hs m
  refine ⟨hm,?_⟩
  rw [← h.map_eq,Measure.map_map hm h.measurable,hl.map_eq]

/-- Send the cut to the right. Both complete rows are independent
and have their original i.i.d. exponential laws. -/
theorem exp_burke_pair (hp : 0 < ρ) (ht : ρ < τ) :
    MeasurePreserving gridTransform (gridPairLaw ρ τ) (gridPairLaw ρ τ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  apply preserving_of_ae_limit
    (fun n : ℕ => (grid_rows_law hp ht).comp (exp_burke_cut hp ht n))
    gridTransform_measurable
  refine .of_forall fun p => ?_
  have hh (i : ℤ) : ∀ᶠ n : ℕ in atTop, i ≤ (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_ge_atTop _)
  change Tendsto (fun n : ℕ => ((gridAtCut n p).1,(gridAtCut n p).2.2)) atTop
    (𝓝 (gridD p.2 p.1,gridR p.2 p.1))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    (tendsto_pi_nhds.mpr fun i => ?_)
  · apply tendsto_const_nhds.congr'
    filter_upwards [hh i] with n hn
    simp [gridAtCut,latticeCut,hn]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hh i] with n hn
    simp [gridAtCut,latticeCut,hn]

end

end StationaryHorizon
