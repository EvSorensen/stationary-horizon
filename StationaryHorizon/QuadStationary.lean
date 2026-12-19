import StationaryHorizon.GridAxes
import StationaryHorizon.QuadValue

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

theorem quad_value_eq (p : GridInput) {h : GridRow} (he : gridDiff h = p.2)
    (hr : GridRegular p.1 h) (k : ℤ) (n m : ℕ) :
    quadValue (quadrantInput k p) n m = gridHeight p.1 h n (k+m) - h k := by
  induction n generalizing m with
  | zero =>
    rw [quadValue]
    exact (quadrant_axes p k he hr.attained.finite m).1.symm
  | succ n ih =>
    induction m with
    | zero =>
      rw [quadValue,Nat.cast_zero,add_zero]
      exact (quadrant_axes p k he hr.attained.finite (n+1)).2.symm
    | succ m hj =>
      rw [quadValue,ih,hj,hr.corner n (k+↑(m+1 : ℕ)),Nat.cast_succ,
        ← add_assoc k,add_sub_cancel_right,max_sub_sub_right]
      change (p.1 (n+1)) (k+m+1) + (_ - h k) = _
      rw [add_sub_assoc]

theorem quad_column_sum (p : GridInput) {h : GridRow} (he : gridDiff h = p.2)
    (hr : GridRegular p.1 h) (k : ℤ) (n m : ℕ) :
    quadValue (quadrantInput k p) n m - quadValue (quadrantInput k p) 0 m =
      ∑ j ∈ Finset.range n, verticalGrid (k+m) p j := by
  rw [quad_value_eq p he hr,quad_value_eq p he hr,grid_boundary,sub_sub_sub_cancel_right]
  exact (quadrant_axes p (k+m) he hr.attained.finite n).2

theorem vertical_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (k : ℤ) :
    MeasurePreserving (verticalGrid k) (gridInputLaw ρ) (iidGrid ℕ (expMeasure (1-ρ))) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  let M := (expMeasure (1-ρ)).prod (iidGrid ℕ (expMeasure 1))
  have hv : MeasurePreserving (fun v : ℕ → ℝ × (ℕ → ℝ) => fun j => (v j).1)
      (iidGrid ℕ M) (iidGrid ℕ (expMeasure (1-ρ))) := by
    refine ⟨Measurable.of_eval fun j => (measurable_pi_apply j).fst,?_⟩
    unfold iidGrid
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
    exact congrArg Measure.infinitePi (funext fun _ => measurePreserving_fst.map_eq)
  have hu : MeasurePreserving Prod.fst (regionLaw ρ) (iidGrid ℕ M) := measurePreserving_fst
  exact hv.comp (hu.comp (quadrant_input_law hp ht k))

end StationaryHorizon
