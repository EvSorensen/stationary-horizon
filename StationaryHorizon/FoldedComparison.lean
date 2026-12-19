import StationaryHorizon.FoldedInput

open Set

namespace StationaryHorizon

theorem folded_anchor (a y : ℝ) (he : a^2 = y^2) :
    IsGreatest {x | IsExitPoint (foldedInput a) (fun u => foldedKernel u 0 y 1) x} a := by
  have ha : -2*(a-a)^2 + foldedKernel a 0 y 1 = 0 := by simp [foldedKernel,he]
  constructor
  · apply (folded_exit_iff a a y 1).mpr
    intro u
    rw [ha]
    exact (folded_score_le a u y zero_lt_one).trans (by nlinarith [sq_nonneg (u-a)])
  intro x hx
  have hh := (folded_exit_iff a x y 1).mp hx a
  rw [ha] at hh
  exact le_of_not_gt fun h => by
    nlinarith only [hh,folded_score_le a x y zero_lt_one,sq_pos_of_pos (sub_pos.mpr h)]

/-- The same folded kernel violates both B.5(ii) and B.5(iii),
even with smooth finite initial data and ordered rightmost exits. -/
theorem folded_comparison_counterexample :
    IsUC (foldedInput (-1)) ∧ IsUC (foldedInput 0) ∧
    UCIncrementOrder (foldedInput (-1)) (foldedInput 0) ∧
    (∀ t > 0, HasExits foldedKernel (foldedInput (-1)) 0 t ∧
      HasExits foldedKernel (foldedInput 0) 0 t) ∧
    IsGreatest {x | IsExitPoint (foldedInput (-1)) (fun u => foldedKernel u 0 1 1) x} (-1) ∧
    IsGreatest {x | IsExitPoint (foldedInput 0) (fun u => foldedKernel u 0 0 1) x} 0 ∧
    evolve foldedKernel (foldedInput 0) 0 1 1 - evolve foldedKernel (foldedInput 0) 0 1 0 <
      evolve foldedKernel (foldedInput (-1)) 0 1 1 - evolve foldedKernel (foldedInput (-1)) 0 1 0 := by
  refine ⟨foldedInput_uc _,foldedInput_uc _,foldedInput_order,
    fun t ht => ⟨folded_has_exits _ ht,folded_has_exits _ ht⟩,
    folded_anchor _ _ (by norm_num),folded_anchor _ _ rfl,?_⟩
  obtain ⟨a,ha,_⟩ := folded_value 0 1
  obtain ⟨_,_,hb⟩ := folded_value 0 0
  obtain ⟨_,_,hc⟩ := folded_value (-1) 1
  obtain ⟨d,hd,_⟩ := folded_value (-1) 0
  have hb' := hb 0
  have hc' := hc (-1)
  have hd' := hd.le.trans (folded_score_le _ _ _ zero_lt_one)
  norm_num [foldedKernel] at ha hb' hc'
  nlinarith only [ha,hb',hc',hd',sq_nonneg (a^2),sq_nonneg (d- -1)]

end StationaryHorizon
