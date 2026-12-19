import StationaryHorizon.GridPairWeight

open Set

namespace StationaryHorizon

noncomputable section

/-- Use unnormalized heights so successive rows compose exactly. -/
def latticeOut (s F : GridRow) : GridRow := fun m => F m + gridS s (gridDiff F) m

theorem latticeOut_diff (s F : GridRow) :
    gridDiff (latticeOut s F) = gridD s (gridDiff F) := by
  funext m
  simp only [gridDiff, latticeOut, gridD]
  ring

theorem latticeOut_max {s F : GridRow} (hs : GridStable s (gridDiff F)) (m : ℤ) :
    IsGreatest {v | ∃ k ≤ m, v = F k + ∑ i ∈ Finset.Icc k m, s i}
      (latticeOut s F m) := by
  have h := grid_reward_max hs m
  constructor
  · obtain ⟨k,hk,he⟩ := h.1
    refine ⟨k,hk,?_⟩
    rw [latticeOut,he,grid_telescope F hk]
    ring
  · rintro _ ⟨k,hk,rfl⟩
    have he : (∑ i ∈ Finset.Icc k m, s i) - (∑ i ∈ Finset.Ioc k m, gridDiff F i)
        ≤ gridS s (gridDiff F) m := h.2 ⟨k,hk,rfl⟩
    rw [grid_telescope F hk] at he
    unfold latticeOut
    linarith only [he]

theorem latticeOut_pair {s a F : GridRow} (ha : GridStable a (gridDiff F))
    (hs : GridStable s (gridD a (gridDiff F))) (m : ℤ) :
    IsGreatest {v | ∃ k j, k ≤ j ∧ j ≤ m ∧ v = F k + pairWeight s a k j m}
      (latticeOut s (latticeOut a F) m) := by
  rw [← latticeOut_diff] at hs
  have h := latticeOut_max hs m
  constructor
  · obtain ⟨j,hj,he⟩ := h.1
    obtain ⟨k,hk,hf⟩ := (latticeOut_max ha j).1
    refine ⟨k,j,hk,hj,?_⟩
    rw [he,hf,pairWeight,add_assoc]
  · rintro _ ⟨k,j,hk,hj,rfl⟩
    rw [pairWeight,← add_assoc]
    have he : F k + ∑ i ∈ Finset.Icc k j, a i ≤ latticeOut a F j :=
      (latticeOut_max ha j).2 ⟨k,hk,rfl⟩
    exact le_trans (add_le_add he le_rfl) (h.2 ⟨j,hj,rfl⟩)

end

end StationaryHorizon
