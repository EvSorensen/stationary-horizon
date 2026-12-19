import StationaryHorizon.GridAttained
import StationaryHorizon.GridForget

open Filter

namespace StationaryHorizon

theorem GridStable.lindley {W I : GridRow} (hs : GridStable W I) (m : ℤ) :
    gridS W I m = W m + max (gridS W I (m-1) - I m) 0 := by
  let p : GridState := (I,0,W)
  obtain ⟨n,hn,hm⟩ := ((grid_scan_forget p hs (m-1)).and
    ((tendsto_add_atTop_nat 1).eventually (grid_scan_forget p hs m))).exists
  have he := grid_scan_rec p m n
  rw [hn,hm] at he
  exact he

def GridRecursion (Y : GridWeights) (H : ℕ → GridRow) :=
  ∀ (n : ℕ) (m : ℤ), H (n+1) m = Y (n+1) m + max (H n m) (H (n+1) (m-1))

theorem grid_recursion {Y : GridWeights} {h : GridRow}
    (hs : ∀ n, GridStable (Y (n+1)) (rowDepartures Y h n)) :
    GridRecursion Y (gridHeight Y h) := by
  have hf := (grid_attained hs).finite
  intro n m
  have he := (hs n).lindley m
  rw [(lattice_queue hf n m).2,(lattice_queue hf n (m-1)).2,
    hf.departures,gridDiff] at he
  have hr : ∀ a b : ℝ, max (b-a) 0 = max a b - a := by
    intro a b
    rcases le_total a b with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right h]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left h,sub_self]
  rw [show gridHeight Y h (n+1) (m-1) - gridHeight Y h n (m-1) -
      (gridHeight Y h n m - gridHeight Y h n (m-1)) =
      gridHeight Y h (n+1) (m-1) - gridHeight Y h n m by ring,hr] at he
  linarith only [he]

theorem grid_no_tie {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    {m : ℤ} {n : ℕ}
    (ht : rowDepartures Y h n m ≠ gridS (Y (n+1)) (rowDepartures Y h n) (m-1)) :
    gridHeight Y h n m ≠ gridHeight Y h (n+1) (m-1) := by
  rw [(lattice_queue hf n (m-1)).2,hf.departures,gridDiff] at ht
  exact fun he => ht (by rw [he])

end StationaryHorizon
