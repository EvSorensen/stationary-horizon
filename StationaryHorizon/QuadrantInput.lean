import StationaryHorizon.GridRegion

open MeasureTheory ProbabilityTheory Filter Topology

namespace StationaryHorizon

noncomputable section

def verticalGrid (k : ℤ) (p : GridInput) (j : ℕ) :=
  gridS (p.1 (j+1)) (gridLayer p j).2 k

def quadrantInput (k : ℤ) (p : GridInput) : GridRegion :=
  (fun j => (verticalGrid k p j,gridRight k (p.1 (j+1))),gridRight k p.2)

theorem stack_right (k : ℤ) (p : GridStack) (n : ℕ) :
    gridRight k (stackPast k p n).2 = gridRight k p.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    funext i
    simp only [gridRight,stackPast,gridApply,Function.comp_apply,Prod.swap_prod_mk,
      latticeCut,ite_eq_right (show ¬ k+i+1 ≤ k by omega)]

theorem stack_read (k : ℤ) (p : GridStack) {n j : ℕ} (hj : j < n) :
    (stackRegion k (stackPast k p n)).1 j = (quadrantInput k (stackInput p)).1 j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      simp only [stackRegion,stackPast,gridApply,Function.update_self,Function.comp_apply,
        Prod.swap_prod_mk,latticeCut,stack_future k p (show n < n+1 by omega),
        quadrantInput,verticalGrid]
      rw [gridS_past (stack_left k p n) le_rfl]
      apply Prod.ext
      · rfl
      funext i
      simp only [gridRight,stackInput,ite_eq_right (show ¬ k+i+1 ≤ k by omega)]
    · simp only [stackRegion,stackPast,gridApply,
        Function.update_of_ne (show j+1 ≠ n+1 by omega)]
      exact ih (by omega)

theorem stack_tendsto (k : ℤ) (p : GridStack) :
    Tendsto (fun n => stackRegion k (stackPast k p n)) atTop
      (𝓝 (quadrantInput k (stackInput p))) := by
  change Tendsto (fun n => ((stackRegion k (stackPast k p n)).1,gridRight k (stackPast k p n).2))
    atTop (𝓝 ((quadrantInput k (stackInput p)).1,gridRight k p.2))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_) ?_
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono
      fun _ hn => (stack_read k p hn).symm)
  · exact tendsto_const_nhds.congr (fun n => (stack_right k p n).symm)

theorem quadrant_input_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (k : ℤ) :
    MeasurePreserving (quadrantInput k) (gridInputLaw ρ) (regionLaw ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have hm : Measurable (quadrantInput k) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      apply Measurable.prodMk
      · exact (measurable_pi_apply k).comp (gridS_measurable
          ((measurable_pi_apply (j+1)).comp measurable_fst)
          (grid_layer_law hp ht j).measurable.snd)
      exact (grid_right_law one_pos k).measurable.comp
        ((measurable_pi_apply (j+1)).comp measurable_fst)
    exact (grid_right_law hp k).measurable.comp measurable_snd
  have h := stack_input_law hp ht
  have hl := preserving_of_ae_limit
    (fun n => (stack_region_law hp ht k).comp (stack_past_law hp ht k n))
    (hm.comp h.measurable) (.of_forall (stack_tendsto k))
  refine ⟨hm,?_⟩
  rw [← h.map_eq,Measure.map_map hm h.measurable,hl.map_eq]

end

end StationaryHorizon
