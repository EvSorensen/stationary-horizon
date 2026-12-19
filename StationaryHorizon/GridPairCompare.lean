import StationaryHorizon.GridPairWeight

namespace StationaryHorizon

/-- A step at the first idle column attains the common upper bound after
the transformation. A step at the last idle column attains it before.
With no idle columns the two scores coincide at every step. -/
theorem pair_comparison {s a : GridRow} (hs : GridStable s a) {k j m : ℤ}
    (hk : k ≤ j) (hm : j ≤ m) :
    (∃ l, k ≤ l ∧ l ≤ m ∧ pairWeight s a k j m ≤
      pairWeight (gridD s a) (gridR s a) k l m) ∧
    (∃ l, k ≤ l ∧ l ≤ m ∧ pairWeight (gridD s a) (gridR s a) k j m ≤
      pairWeight s a k l m) := by
  let t := (Finset.Icc k m).filter (fun i => 0 < gridIdle s a i)
  have ht (i : ℤ) : i ∈ t ↔ (k ≤ i ∧ i ≤ m) ∧ 0 < gridIdle s a i := by
    simp [t]
  have hz (i : ℤ) (hi : k ≤ i ∧ i ≤ m) (hn : i ∉ t) : gridIdle s a i = 0 :=
    le_antisymm (le_of_not_gt fun hp => hn ((ht i).2 ⟨hi,hp⟩)) (grid_idle_nonneg _ _ _)
  by_cases h : t.Nonempty
  · obtain ⟨⟨hu,hv⟩,hp⟩ := (ht _).1 (t.min'_mem h)
    obtain ⟨⟨hx,hy⟩,hq⟩ := (ht _).1 (t.max'_mem h)
    constructor
    · refine ⟨_,hu,hv,?_⟩
      have he : ∑ i ∈ Finset.Ico k (t.min' h), gridIdle s a i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hi,hl⟩ := Finset.mem_Ico.1 hi
        exact hz i ⟨hi,hl.le.trans hv⟩ fun hm' => hl.not_ge (t.min'_le _ hm')
      rw [pair_original hs hk hm, pair_transformed s a hu hv, grid_wait_zero hp,
        he, sub_zero, sub_zero]
      exact (sub_le_self _ (Finset.sum_nonneg fun i _ => grid_idle_nonneg s a i)).trans
        (sub_le_self _ (grid_wait_nonneg s a j))
    · refine ⟨_,hx,hy,?_⟩
      have he : ∑ i ∈ Finset.Ioc (t.max' h) m, gridIdle s a i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hl,hi⟩ := Finset.mem_Ioc.1 hi
        exact hz i ⟨hx.trans hl.le,hi⟩ fun hm' => hl.not_ge (t.le_max' _ hm')
      rw [pair_transformed s a hk hm, pair_original hs hx hy, grid_wait_zero hq,
        he, sub_zero, sub_zero]
      exact (sub_le_self _ (Finset.sum_nonneg fun i _ => grid_idle_nonneg s a i)).trans
        (sub_le_self _ (grid_wait_nonneg s a j))
  · have he : pairWeight s a k j m = pairWeight (gridD s a) (gridR s a) k j m := by
      have hr : ∑ i ∈ Finset.Ioc j m, gridIdle s a i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hl,hi⟩ := Finset.mem_Ioc.1 hi
        exact hz i ⟨hk.trans hl.le,hi⟩ fun hi' => h ⟨i,hi'⟩
      have hl : ∑ i ∈ Finset.Ico k j, gridIdle s a i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hi,hl⟩ := Finset.mem_Ico.1 hi
        exact hz i ⟨hi,hl.le.trans hm⟩ fun hi' => h ⟨i,hi'⟩
      rw [pair_original hs hk hm, pair_transformed s a hk hm, hr, hl]
    exact ⟨⟨j,hk,hm,he.le⟩,⟨j,hk,hm,he.ge⟩⟩

end StationaryHorizon
