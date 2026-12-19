import StationaryHorizon.GridCorner
import StationaryHorizon.LatticeCut

namespace StationaryHorizon

noncomputable section

/-- Path across two rows with the vertical step in column j. -/
def pairWeight (s a : GridRow) (k j m : ℤ) :=
  (∑ i ∈ Finset.Icc k j, a i) + ∑ i ∈ Finset.Icc j m, s i

def gridIdle (s a : GridRow) (j : ℤ) := a j - gridR s a j
def gridWait (s a : GridRow) (j : ℤ) := gridS s a (j-1) - gridR s a j

theorem grid_idle_nonneg (s a : GridRow) (j : ℤ) : 0 ≤ gridIdle s a j :=
  sub_nonneg.mpr (min_le_left _ _)

theorem grid_wait_nonneg (s a : GridRow) (j : ℤ) : 0 ≤ gridWait s a j :=
  sub_nonneg.mpr (min_le_right _ _)

theorem grid_wait_zero {s a : GridRow} {j : ℤ} (hp : 0 < gridIdle s a j) :
    gridWait s a j = 0 := by
  unfold gridIdle gridR at hp
  unfold gridWait gridR
  rcases le_total (a j) (gridS s a (j-1)) with h|h
  · rw [min_eq_left h, sub_self] at hp
    exact (lt_irrefl _ hp).elim
  · rw [min_eq_right h, sub_self]

theorem GridStable.wait {s a : GridRow} (h : GridStable s a) (j : ℤ) :
    gridS s a j = s j + gridWait s a j := by
  rw [h.lindley, gridWait, gridR]
  rcases le_total (a j) (gridS s a (j-1)) with e|e
  · rw [min_eq_left e, max_eq_left (sub_nonneg.mpr e)]
  · rw [min_eq_right e, max_eq_right (sub_nonpos.mpr e), sub_self]

theorem GridStable.idle {s a : GridRow} (h : GridStable s a) (j : ℤ) :
    gridD s a j = s j + gridIdle s a j := by
  rw [gridD, h.wait, gridIdle, gridWait]
  ring

theorem grid_prefix_departures (s a : GridRow) {k j : ℤ} (h : k ≤ j) :
    ∑ i ∈ Finset.Icc k j, gridD s a i =
      (∑ i ∈ Finset.Icc k j, a i) + (gridS s a j - gridS s a (k-1)) := by
  have e : Finset.Icc k j = Finset.Ioc (k-1) j := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e, ← grid_telescope _ (show k-1 ≤ j by omega), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gridD, gridDiff, add_sub_assoc]

theorem grid_split_sum (f : GridRow) {k j m : ℤ} (hk : k ≤ j) (hm : j ≤ m) :
    ∑ i ∈ Finset.Icc k m, f i =
      (∑ i ∈ Finset.Icc k j, f i) + ∑ i ∈ Finset.Ioc j m, f i := by
  have e : Finset.Icc k m = Finset.Icc k j ∪ Finset.Ioc j m := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e, Finset.sum_union]
  simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem grid_left_sum (f : GridRow) {j m : ℤ} (hm : j ≤ m) :
    ∑ i ∈ Finset.Icc j m, f i = f j + ∑ i ∈ Finset.Ioc j m, f i := by
  rw [grid_split_sum f (le_refl j) hm]
  simp

def pairBase (s a : GridRow) (k m : ℤ) :=
  (∑ i ∈ Finset.Icc k m, gridD s a i) + gridS s a (k-1)

theorem pair_original {s a : GridRow} (hs : GridStable s a) {k j m : ℤ}
    (hk : k ≤ j) (hm : j ≤ m) :
    pairWeight s a k j m = pairBase s a k m - gridWait s a j -
      ∑ i ∈ Finset.Ioc j m, gridIdle s a i := by
  rw [pairWeight, pairBase, grid_left_sum s hm, grid_split_sum _ hk hm,
    grid_prefix_departures s a hk, hs.wait j]
  have e : ∑ i ∈ Finset.Ioc j m, gridD s a i =
      ∑ i ∈ Finset.Ioc j m, (s i + gridIdle s a i) :=
    Finset.sum_congr rfl fun i _ => hs.idle i
  rw [e, Finset.sum_add_distrib]
  ring

theorem pair_transformed (s a : GridRow) {k j m : ℤ} (hk : k ≤ j) (hm : j ≤ m) :
    pairWeight (gridD s a) (gridR s a) k j m =
      pairBase s a k m - gridWait s a j - ∑ i ∈ Finset.Ico k j, gridIdle s a i := by
  have e : Finset.Icc k j = insert j (Finset.Ico k j) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [pairWeight, pairBase, grid_left_sum _ hm, grid_split_sum _ hk hm,
    grid_prefix_departures s a hk, e, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), gridWait, gridD]
  simp only [gridIdle, Finset.sum_sub_distrib]
  ring

end

end StationaryHorizon
