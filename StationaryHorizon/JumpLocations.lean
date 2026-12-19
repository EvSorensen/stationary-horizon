import StationaryHorizon.GridExpectation

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

/-- An upward jump at x for a nondecreasing step function. -/
def riseSet (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Ioc a b ∧ ∀ y ∈ Ico a x, f y < f x}

variable {f : ℝ → ℝ} {a b : ℝ}

theorem riseSet_inj (f : ℝ → ℝ) : InjOn f (riseSet f a b) := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact ((hy.2 x ⟨hx.1.1.le,h⟩).ne hxy).elim
  · exact h
  · exact ((hx.2 y ⟨hy.1.1.le,h⟩).ne hxy.symm).elim

/-- Every value after the first appears for the first time at a rise.
Right continuity makes the infimum of the level set an attainment. -/
theorem riseSet_image (hf : Monotone f) (hc : ∀ x, ContinuousWithinAt f (Ici x) x) :
    f '' riseSet f a b = f '' Icc a b \ {f a} := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,⟨hx.1.1.le,hx.1.2⟩,rfl⟩,(hx.2 a ⟨le_rfl,hx.1.1⟩).ne'⟩
  · rintro ⟨⟨x,hx,rfl⟩,hx'⟩
    let A := Icc a b ∩ f ⁻¹' {f x}
    have hn : A.Nonempty := ⟨x,hx,rfl⟩
    have hb : BddBelow A := ⟨a,fun _ hy => hy.1.1⟩
    have h₁ : a ≤ sInf A := le_csInf hn fun _ hy => hy.1.1
    have h₂ : sInf A ≤ b := (csInf_le hb (show x ∈ A from ⟨hx,rfl⟩)).trans hx.2
    have he : f (sInf A) = f x := by
      apply le_antisymm (hf (csInf_le hb (show x ∈ A from ⟨hx,rfl⟩)))
      by_contra! hl
      obtain ⟨u,hu,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        ((hc _).preimage_mem_nhdsWithin (gt_mem_nhds hl))
      obtain ⟨y,hy,hyu⟩ := exists_lt_of_csInf_lt hn hu
      have ht : f y < f x := hs ⟨csInf_le hb hy,hyu⟩
      exact ht.ne hy.2
    have ha : a < sInf A := h₁.lt_of_ne fun h => hx' (he.symm.trans (congrArg f h.symm))
    refine ⟨sInf A, ⟨⟨ha,h₂⟩, fun y hy => ?_⟩, he⟩
    refine (hf hy.2.le).lt_of_ne fun h => hy.2.not_ge (csInf_le hb ?_)
    exact ⟨⟨hy.1,hy.2.le.trans h₂⟩,h.trans he⟩

theorem totalChanges_ncard (hf : Monotone f) (hc : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hab : a ≤ b) (hfin : (f '' Icc a b).Finite) :
    totalChanges f a b = ((riseSet f a b).ncard : ℝ≥0∞) := by
  have hbound (n : ℕ) : gridChanges f n a b + 1 ≤ (f '' Icc a b).ncard := by
    have h := ncard_le_ncard (grid_subset f n hab) hfin
    rwa [ncard_coe_finset, grid_card hf _ hab] at h
  have hb : BddAbove (range fun n => gridChanges f n a b) := by
    refine ⟨(f '' Icc a b).ncard, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (Nat.le_succ _).trans (hbound n)
  obtain ⟨N,hN⟩ := grid_stabilizes hf hc hab hb
  have he := congrArg Set.ncard (hN N le_rfl)
  rw [ncard_coe_finset, grid_card hf _ hab] at he
  rw [← (riseSet_inj f).ncard_image, riseSet_image hf hc,
    ncard_sdiff_singleton_of_mem (mem_image_of_mem f (left_mem_Icc.mpr hab)), ← he,
    Nat.add_sub_cancel]
  apply le_antisymm _ (le_iSup (fun n => (gridChanges f n a b : ℝ≥0∞)) N)
  apply iSup_le
  intro n
  apply Nat.cast_le.mpr
  exact Nat.le_of_succ_le_succ ((hbound n).trans_eq he.symm)

theorem mem_riseSet_iff (hf : Monotone f) (hfin : (f '' Icc a b).Finite)
    {x l : ℝ} (hx : x ∈ Ioc a b) (hl : Tendsto f (𝓝[<] x) (𝓝 l)) :
    x ∈ riseSet f a b ↔ l < f x := by
  constructor
  · intro h
    have hsub : (f '' Ico a x).Finite :=
      hfin.subset (image_mono fun _ hy => ⟨hy.1, hy.2.le.trans hx.2⟩)
    have hm : l ∈ f '' Ico a x := by
      apply hsub.isClosed.mem_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds hx.1)] with y hy hy'
      exact mem_image_of_mem f ⟨le_of_lt hy',hy⟩
    obtain ⟨y,hy,rfl⟩ := hm
    exact h.2 y hy
  · intro h
    refine ⟨hx, fun y hy => lt_of_le_of_lt (ge_of_tendsto hl ?_) h⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy.2)] with z hz
    exact hf (le_of_lt hz)

end
end StationaryHorizon
