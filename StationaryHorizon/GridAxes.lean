import StationaryHorizon.QuadrantInput
import StationaryHorizon.GridRegular

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

/-- Anchor a two-sided sequence of increments at height zero. -/
def gridPrimitive (I : GridRow) : GridRow
  | .ofNat n => ∑ j ∈ Finset.range n, I (j+1)
  | .negSucc n => -∑ j ∈ Finset.range (n+1), I (-↑j)

theorem grid_primitive_zero (I : GridRow) : gridPrimitive I 0 = 0 := by
  change (∑ j ∈ Finset.range 0, I (↑j+1)) = 0
  simp

theorem grid_primitive_diff (I : GridRow) : gridDiff (gridPrimitive I) = I := by
  funext m
  rw [gridDiff]
  cases m with
  | ofNat m =>
    cases m with
    | zero =>
      change gridPrimitive I 0 - gridPrimitive I (.negSucc 0) = I 0
      rw [grid_primitive_zero,gridPrimitive]
      simp
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by change (↑(n+1 : ℕ) : ℤ) - 1 = ↑n; omega,gridPrimitive,gridPrimitive,
        Finset.sum_range_succ]
      rw [show Int.ofNat (n+1) = (n : ℤ)+1 by exact Nat.cast_succ n]
      ring
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega,gridPrimitive,gridPrimitive,
      Finset.sum_range_succ _ (n+1),show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) by omega]
    ring

/-- The boundary scores of the quadrant are exactly the ordinary
partial sums of the sampled horizontal and vertical increments. -/
theorem quadrant_axes (p : GridInput) (k : ℤ) {h : GridRow} (he : gridDiff h = p.2)
    (hf : GridFinite p.1 h) (n : ℕ) :
    gridHeight p.1 h 0 (k+n) - h k = ∑ i ∈ Finset.range n, (quadrantInput k p).2 i ∧
    gridHeight p.1 h n k - h k = ∑ i ∈ Finset.range n, ((quadrantInput k p).1 i).1 := by
  induction n with
  | zero => simp [grid_boundary]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hj : ((quadrantInput k p).1 n).1 =
        gridHeight p.1 h (n+1) k - gridHeight p.1 h n k := by
      change verticalGrid k p n = _
      rw [verticalGrid,grid_layer_departures p he,(lattice_queue hf n k).2]
    have hi : (quadrantInput k p).2 n = h (k+n+1) - h (k+n) := by
      change p.2 (k+n+1) = _
      rw [← he,gridDiff,add_sub_cancel_right]
    rw [hj,hi,← ih.1,← ih.2,grid_boundary,Nat.cast_succ,← add_assoc]
    constructor <;> ring

end

end StationaryHorizon
