import StationaryHorizon.RecordWindow
import StationaryHorizon.TrialEstimate

open MeasureTheory PathLaws Set Filter
open scoped NNReal Topology

namespace StationaryHorizon

variable {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]

theorem recordWindow_bound (hb : IsTwoSidedBrownianReal id μ) (j : Bool)
    {n : ℕ} (hn : 0 < n) :
    (quadLaw μ).real (recordWindow j) ≤ gridCost n := by
  let δ := (n:ℝ≥0)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have he : (n:ℝ)*δ = 1 := by simp [δ,hn.ne']
  let S := fun i : Fin n => gridCut (gridStart δ i) δ ⁻¹' cellTrial n j
  have hs : recordWindow j ⊆ ⋃ i, S i := fun _ hp => mem_iUnion.mpr (grid_trial he hp)
  refine le_trans (measureReal_mono hs) ((measureReal_iUnion_fintype_le S).trans ?_)
  have h (i : Fin n) : (quadLaw μ).real (S i) ≤
      ∫ p, cellBound n (cellRadius p) ∂quadLaw wiener := by
    unfold S
    rw [(gridCut_law hb _ hd).measureReal_preimage (cellTrial_measurable _ _).nullMeasurableSet]
    exact trial_estimate n j
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq
  simp [gridCost]

/-- Four independent two-sided standard Brownian motions have no
simultaneous records of the three required forms in a fixed window. -/
theorem recordWindow_null (hb : IsTwoSidedBrownianReal id μ) (j : Bool) :
    quadLaw μ (recordWindow j) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds gridCost_limit
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact recordWindow_bound hb j hn

end StationaryHorizon
