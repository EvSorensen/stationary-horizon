import StationaryHorizon.MeanOn

open MeasureTheory Set MeasurableSpace
open scoped ENNReal

namespace StationaryHorizon

variable {Ω X : Type*} [MeasurableSpace Ω] [m : MeasurableSpace X]
    {P : Measure Ω} {K : Ω → Measure X} {μ : Measure X} {C : Set (Set X)}

/-- Extend an expected count identity inside a finite window. -/
theorem mean_on_window {U : Set X} (hu : MeasurableSet U) (hfin : μ U ≠ ∞)
    (hgen : m = generateFrom C) (hp : IsPiSystem C)
    (h : HasMeanOn P K U (μ U))
    (hb : ∀ S ∈ C, HasMeanOn P K (U ∩ S) (μ (U ∩ S))) {S : Set X} (hs : MeasurableSet S) :
    HasMeanOn P K (U ∩ S) (μ (U ∩ S)) := by
  induction S, hs using MeasurableSpace.induction_on_inter hgen hp with
  | empty => rw [inter_empty]; exact HasMeanOn.empty
  | basic S hS => exact hb S hS
  | compl S hS ih =>
    rw [show U ∩ Sᶜ = U \ (U ∩ S) by ext; simp]
    exact h.sdiff ih inter_subset_left (hu.inter hS)
      (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  | iUnion F hd hm ih =>
    rw [inter_iUnion]
    refine HasMeanOn.disjoint_union ?_ (fun i => hu.inter (hm i)) ih
    intro i j hij
    exact (hd hij).mono inter_subset_right inter_subset_right

/-- Uniqueness of the intensity from counts on a generating family
with a nested exhaustion. No independence of different counts is needed. -/
theorem mean_from_generator (hgen : m = generateFrom C) (hp : IsPiSystem C)
    (hb : ∀ S ∈ C, HasMeanOn P K S (μ S))
    (F : ℕ → Set X) (hF : ∀ n, F n ∈ C) (hf : ∀ n, μ (F n) ≠ ∞)
    (hm : Monotone F) (ha : ⋃ n, F n = univ) {S : Set X} (hs : MeasurableSet S) :
    HasMeanOn P K S (μ S) := by
  have h (n : ℕ) : HasMeanOn P K (F n ∩ S) (μ (F n ∩ S)) := by
    have hn : MeasurableSet (F n) := hgen ▸ measurableSet_generateFrom (hF n)
    refine mean_on_window hn (hf n) hgen hp (hb _ (hF n)) ?_ hs
    intro T ht
    rcases (F n ∩ T).eq_empty_or_nonempty with he|he
    · rw [he]
      exact HasMeanOn.empty
    exact hb _ (hp _ (hF n) _ ht he)
  have hlim := HasMeanOn.increasing_union
    (F := fun n => F n ∩ S) (fun _ _ hij => inter_subset_inter (hm hij) (Subset.refl _)) h
  rw [← iUnion_inter,ha,univ_inter] at hlim
  exact hlim

end StationaryHorizon
