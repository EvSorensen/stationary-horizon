import StationaryHorizon.WindowJumps

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : ℝ → PinnedPath}

/-- The increase of any increment across a jump is nonnegative and
bounded by the total increase across the direction interval. -/
theorem jump_bounds (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    {a b t : ℝ} (ht : t ∈ Ioc a b) {x y : ℝ} (hxy : x ≤ y) :
    g a y - g a x ≤ leftProfile g t y - leftProfile g t x ∧
    leftProfile g t y - leftProfile g t x ≤ g t y - g t x ∧
    g t y - g t x ≤ g b y - g b x := by
  refine ⟨ge_of_tendsto ((leftProfile_limit hd y t).sub (leftProfile_limit hd x t)) ?_,
    leftProfile_order hd ho t x y hxy,ho _ _ ht.2 x y hxy⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with u hu
  exact ho _ _ (le_of_lt hu) _ _ hxy

theorem jump_eq_of_equal (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    {a b t : ℝ} (ht : t ∈ Ioc a b) {x : ℝ} (hx : g a x = g b x) :
    leftProfile g t x = g t x := by
  have h0 := leftProfile_zero hd t
  rcases le_total 0 x with h | h
  · obtain ⟨h₁,h₂,h₃⟩ := jump_bounds hd ho ht h
    linarith only [h₁,h₂,h₃,hx,h0,(g a).2,(g b).2,(g t).2]
  · obtain ⟨h₁,h₂,h₃⟩ := jump_bounds hd ho ht h
    linarith only [h₁,h₂,h₃,hx,h0,(g a).2,(g b).2,(g t).2]

theorem jump_nested (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    {x y u v : ℝ} (hx : u ≤ x) (hy : y ≤ v) :
    incrementJumps g x y ⊆ incrementJumps g u v := by
  intro t ht
  change leftProfile g t y - leftProfile g t x < g t y - g t x at ht
  change leftProfile g t v - leftProfile g t u < g t v - g t u
  linarith only [ht,leftProfile_order hd ho t u x hx,leftProfile_order hd ho t y v hy]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.all_jump_witnesses (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, a < b → ∀ x y : ℝ, x < y →
      G ω a y - G ω a x < G ω b y - G ω b x →
      ∃ t ∈ Ioc a b, t ∈ incrementJumps (G ω) x y := by
  filter_upwards [h.order hd,h.all_finite_increments hm hd] with ω ho hf
  intro a b hab x y hxy he
  have hmono : Monotone (directionIncrement G x y ω) :=
    fun _ _ ht => ho _ _ ht x y hxy.le
  obtain ⟨t,ht,_⟩ := exists_rise hmono (right_directionIncrement hd x y ω) hab.le he
  rw [← incrementJumps_Ioc ω (hd ω) hmono (hf x y a b)] at ht
  exact ⟨t,ht.1,ht.2⟩

end
end StationaryHorizon
