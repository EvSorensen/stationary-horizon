import StationaryHorizon.CellRadius
import StationaryHorizon.CellBound

open MeasureTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

def gridCost (n : ℕ) :=
  (n:ℝ) * (∫ p, cellBound n (cellRadius p) ∂quadLaw wiener)

theorem gridCost_limit : Tendsto gridCost atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ => fun p => n * cellBound n (cellRadius p))
    (f := fun _ => (0:ℝ)) (fun p => 4 * cellRadius p ^ 2)
    (fun n => (measurable_const.mul ((cellBound_mono n).measurable.comp
      cellRadius_measurable)).aestronglyMeasurable)
    (cellRadius_square.integrable_sq.const_mul 4)
    (fun n => .of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (cellBound_nonneg _ _))]
      exact (cellBound_upper n (cellRadius_pos p)).2)
    (.of_forall fun p => cellBound_limit (cellRadius_pos p))
  unfold gridCost
  simpa only [integral_zero,integral_const_mul] using h

end
end StationaryHorizon
