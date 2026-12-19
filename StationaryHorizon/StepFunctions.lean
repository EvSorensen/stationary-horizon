import StationaryHorizon.JumpLocations

open Filter Set
open scoped Topology

namespace StationaryHorizon

theorem finite_image_of_fibers {ι α β : Type*} [Nonempty ι] {s : Set ι}
    {f : ι → α} {g : ι → β} (hf : (f '' s).Finite)
    (he : ∀ i j, f i = f j → g i = g j) : (g '' s).Finite := by
  refine (hf.image (g ∘ Function.invFun f)).subset ?_
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨f i,mem_image_of_mem _ hi,he _ _ (Function.invFun_eq (mem_range_self i))⟩

theorem eventually_eq_of_finite_range {ι α : Type*} [TopologicalSpace α] [T1Space α]
    {l : Filter ι} {f : ι → α} {x : α} {s : Set ι} (hs : s ∈ l)
    (hf : (f '' s).Finite) (ht : Tendsto f l (𝓝 x)) : ∀ᶠ i in l, f i = x := by
  have hu : (f '' s \ {x})ᶜ ∈ 𝓝 x :=
    (hf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [hs, ht.eventually hu] with i hi h
  by_contra he
  exact h ⟨mem_image_of_mem _ hi,he⟩

/-- Local constancy to both sides of each parameter for a càdlàg
process whose range on every compact interval is finite. -/
theorem locally_constant_sides {α : Type*} [TopologicalSpace α] [T1Space α]
    {f : ℝ → α} (hf : ∀ a b, (f '' Icc a b).Finite)
    {t : ℝ} {l : α} (hl : Tendsto f (𝓝[<] t) (𝓝 l)) (hr : Tendsto f (𝓝[>] t) (𝓝 (f t))) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ u ∈ Ioo (t-ε) t, f u = l) ∧ (∀ u ∈ Ioo t (t+ε), f u = f t) := by
  obtain ⟨a, ha, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (eventually_eq_of_finite_range (Icc_mem_nhdsLT (sub_lt_self t one_pos)) (hf _ _) hl)
  obtain ⟨b, hb, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_eq_of_finite_range (Icc_mem_nhdsGT (lt_add_of_pos_right t one_pos)) (hf _ _) hr)
  refine ⟨min (t-a) (b-t), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), ?_, ?_⟩
  · intro u h
    exact hu ⟨by linarith only [min_le_left (t-a) (b-t), h.1],h.2⟩
  · intro u h
    exact hv ⟨h.1,by linarith only [min_le_right (t-a) (b-t), h.2]⟩

theorem finite_riseSet {f : ℝ → ℝ} {a b : ℝ} (hfin : (f '' Icc a b).Finite) :
    (riseSet f a b).Finite := by
  apply Set.Finite.of_finite_image _ (riseSet_inj f)
  exact hfin.subset (image_mono fun _ hx => ⟨hx.1.1.le,hx.1.2⟩)

theorem exists_rise {f : ℝ → ℝ} (hf : Monotone f)
    (hc : ∀ x, ContinuousWithinAt f (Ici x) x) {a b : ℝ} (hab : a ≤ b) (he : f a < f b) :
    ∃ t ∈ riseSet f a b, f t = f b := by
  change f b ∈ f '' riseSet f a b
  rw [riseSet_image hf hc]
  exact ⟨mem_image_of_mem f (right_mem_Icc.mpr hab), he.ne'⟩

end StationaryHorizon
