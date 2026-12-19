import StationaryHorizon.GridReward

open Set Filter

namespace StationaryHorizon

theorem grid_reward_max {ω I : GridRow} (hs : GridStable ω I) (m : ℤ) :
    IsGreatest (sojournScores ω I m) (gridS ω I m) := by
  let f := gridReward ω I m
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hs m).2.eventually (eventually_le_atBot (f 0)))
  obtain ⟨i,hi,hm⟩ := (Finset.range (N+1)).exists_max_image f
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hg : IsGreatest (Set.range f) (f i) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨j,rfl⟩
    by_cases hj : j < N+1
    · exact hm _ (Finset.mem_range.mpr hj)
    exact (hN j (by omega)).trans (hm 0 (Finset.mem_range.mpr (by omega)))
  unfold gridS
  rw [← grid_reward_range,hg.csSup_eq]
  exact hg

def GridAttained (Y : GridWeights) (h : GridRow) :=
  ∀ n m, IsGreatest (gridScores Y h n m) (gridHeight Y h n m)

theorem GridAttained.finite {Y : GridWeights} {h : GridRow} (ha : GridAttained Y h) :
    GridFinite Y h := fun n m => ⟨_,(ha n m).2⟩

theorem grid_attained_step {Y : GridWeights} {h : GridRow} {n : ℕ}
    (ha : ∀ m, IsGreatest (gridScores Y h n m) (gridHeight Y h n m))
    (hs : GridStable (Y (n+1)) (gridDiff (gridHeight Y h n))) (m : ℤ) :
    IsGreatest (gridScores Y h (n+1) m)
      (gridHeight Y h n m + gridS (Y (n+1)) (gridDiff (gridHeight Y h n)) m) := by
  have hmax := grid_reward_max hs m
  constructor
  · obtain ⟨j,hj,he⟩ := hmax.1
    obtain ⟨k,v,p,hv⟩ := (ha j).1
    refine ⟨k,_,p.step hj,?_⟩
    rw [he,grid_telescope _ hj,hv]
    ring
  rintro _ ⟨k,v,p,rfl⟩
  cases p with
  | @step _ j w _ q hj =>
    have hu := hmax.2 (show (∑ i ∈ Finset.Icc j m, Y (n+1) i) -
      ∑ i ∈ Finset.Ioc j m, gridDiff (gridHeight Y h n) i ∈ _ from ⟨j,hj,rfl⟩)
    rw [grid_telescope _ hj] at hu
    have hw : h k + w ≤ gridHeight Y h n j := (ha j).2 ⟨k,w,q,rfl⟩
    linarith only [hu,hw]

theorem grid_attained {Y : GridWeights} {h : GridRow}
    (hs : ∀ n, GridStable (Y (n+1)) (rowDepartures Y h n)) : GridAttained Y h := by
  have hi (n : ℕ) : (∀ m, IsGreatest (gridScores Y h n m) (gridHeight Y h n m)) ∧
      rowDepartures Y h n = gridDiff (gridHeight Y h n) := by
    induction n with
    | zero =>
      rw [grid_boundary]
      refine ⟨fun m => ⟨⟨m,0,.start,by simp⟩,?_⟩,rfl⟩
      rintro _ ⟨k,v,p,rfl⟩
      cases p
      simp
    | succ n ih =>
      have hst := hs n
      rw [ih.2] at hst
      have hg := grid_attained_step ih.1 hst
      have he (m : ℤ) : gridHeight Y h (n+1) m = gridHeight Y h n m +
          gridS (Y (n+1)) (gridDiff (gridHeight Y h n)) m := (hg m).csSup_eq
      constructor
      · intro m
        rw [he]
        exact hg m
      funext m
      rw [rowDepartures,ih.2,gridD]
      unfold gridDiff
      rw [he,he]
      unfold gridDiff
      ring
  exact fun n => (hi n).1

end StationaryHorizon
