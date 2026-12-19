import StationaryHorizon.WindowSteps

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.all_finite_increments (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ x y a b : ℝ, (directionIncrement G x y ω '' Icc a b).Finite := by
  filter_upwards [h.all_finite_windows hm hd] with ω hf
  intro x y a b
  let r := max |x| |y|
  have hx : x ∈ Icc (-r) r := abs_le.mp (le_max_left _ _)
  have hy : y ∈ Icc (-r) r := abs_le.mp (le_max_right _ _)
  apply finite_image_of_fibers (hf r a b)
  intro i j he
  exact congrArg₂ (· - ·) (DFunLike.congr_fun he ⟨y,hy⟩) (DFunLike.congr_fun he ⟨x,hx⟩)

theorem countable_of_finite_Icc {s : Set ℝ} (h : ∀ a b, (Icc a b ∩ s).Finite) :
    s.Countable := by
  apply (countable_iUnion (fun n : ℕ => (h (-(n:ℝ)) n).countable)).mono
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le,ht⟩

/-- Local finiteness, countability and infinitely many jumps for all
spatial intervals on the same event. -/
theorem HorizonLaws.all_jump_counts (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ, x < y →
      (∀ a b : ℝ, (Icc a b ∩ incrementJumps (G ω) x y).Finite) ∧
      (incrementJumps (G ω) x y).Countable ∧ (incrementJumps (G ω) x y).Infinite := by
  filter_upwards [h.all_finite_increments hm hd, h.all_increment_limits hd] with ω hf hl
  intro x y hxy
  obtain ⟨ho, ht, _⟩ := hl x y hxy
  have he (a b : ℝ) := incrementJumps_Ioc (x := x) (y := y) ω (hd ω) ho (hf x y a b)
  have hfin (a b : ℝ) : (Icc a b ∩ incrementJumps (G ω) x y).Finite := by
    have h' := finite_riseSet (hf x y (a-1) b)
    rw [← he] at h'
    exact h'.subset (fun _ hx => ⟨⟨(sub_lt_self a one_pos).trans_le hx.1.1,hx.1.2⟩,hx.2⟩)
  refine ⟨hfin, countable_of_finite_Icc hfin, fun hn => ?_⟩
  obtain ⟨a,ha⟩ := hn.bddAbove
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (ht.eventually (eventually_gt_atTop (directionIncrement G x y ω a)))).exists
  obtain ⟨t,ht',_⟩ := exists_rise (f := directionIncrement G x y ω) ho
    (right_directionIncrement hd x y ω) hb hb'
  rw [← he] at ht'
  exact ht'.1.1.not_ge (ha ht'.2)

end
end StationaryHorizon
