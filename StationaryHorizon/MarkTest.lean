import StationaryHorizon.RecordPath

open MeasureTheory MeasurableSpace Set
open scoped NNReal

namespace StationaryHorizon

/-- Strict lower tests form a generating family closed under
intersections. A path satisfying a test still satisfies it for
sufficiently small positive perturbations of the drift. -/
inductive MarkTest : Set WienerPath → Prop
  | all : MarkTest univ
  | threshold (t : ℝ≥0) (z : ℝ) : MarkTest {w | w t < z}
  | inter {A B} : MarkTest A → MarkTest B → MarkTest (A ∩ B)

theorem MarkTest.measurable {A : Set WienerPath} (h : MarkTest A) : MeasurableSet A := by
  induction h with
  | all => exact MeasurableSet.univ
  | threshold t z => exact (ContinuousMap.measurable_eval t) measurableSet_Iio
  | inter _ _ hA hB => exact hA.inter hB

theorem MarkTest.window {A : Set WienerPath} (h : MarkTest A) :
    ∃ k : ℝ≥0, ∀ w v : WienerPath, (∀ t ≤ k, w t = v t) → (w ∈ A ↔ v ∈ A) := by
  induction h with
  | all => exact ⟨0,fun _ _ _ => Iff.rfl⟩
  | threshold t z => exact ⟨t,fun w v he => by simp only [mem_ofPred_eq,he t le_rfl]⟩
  | inter _ _ hA hB =>
    obtain ⟨s,hs⟩ := hA
    obtain ⟨t,ht⟩ := hB
    exact ⟨max s t,fun w v h => and_congr
      (hs w v fun u hu => h u (hu.trans (le_max_left _ _)))
      (ht w v fun u hu => h u (hu.trans (le_max_right _ _)))⟩

theorem markTest_pi : IsPiSystem {A | MarkTest A} :=
  fun _ ha _ hb _ => MarkTest.inter ha hb

theorem markTest_generate :
    (inferInstance : MeasurableSpace WienerPath) = generateFrom {A | MarkTest A} := by
  refine le_antisymm ?_ (generateFrom_le fun _ h => MarkTest.measurable h)
  have h {Z : Type} [MeasurableSpace Z] (g : Z → WienerPath)
      (hg : ∀ t z, MeasurableSet {w | g w t < z}) : Measurable g :=
    ContinuousMap.measurable_iff_eval.mpr fun t => measurable_of_Iio (hg t)
  have he := @h WienerPath (generateFrom {A | MarkTest A}) id fun t z =>
    measurableSet_generateFrom (show {w : WienerPath | w t < z} ∈ {A | MarkTest A}
      from MarkTest.threshold t z)
  exact fun _ hs => he hs

end StationaryHorizon
