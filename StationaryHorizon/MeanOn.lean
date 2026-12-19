import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory Set
open scoped ENNReal Function

namespace StationaryHorizon

/-- Expectation on an event together with measurability of the count. -/
def HasMeanOn {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (K : Ω → Measure X) (S : Set X) (c : ℝ≥0∞) : Prop :=
  AEMeasurable (fun ω => K ω S) P ∧ (∫⁻ ω, K ω S ∂P) = c

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {K : Ω → Measure X} {μ : Measure X}

theorem HasMeanOn.empty : HasMeanOn P K ∅ (μ ∅) := by
  simp [HasMeanOn]

theorem HasMeanOn.sdiff {S T : Set X} (hs : HasMeanOn P K S (μ S))
    (ht : HasMeanOn P K T (μ T)) (h : T ⊆ S) (hm : MeasurableSet T) (hf : μ T ≠ ∞) :
    HasMeanOn P K (S \ T) (μ (S \ T)) := by
  have hi := ht.2.trans_ne hf
  have he : (fun ω => K ω (S \ T)) =ᵐ[P] fun ω => K ω S - K ω T :=
    (ae_lt_top' ht.1 hi).mono fun _ hw => measure_sdiff h hm.nullMeasurableSet hw.ne
  refine ⟨(hs.1.sub ht.1).congr he.symm,?_⟩
  rw [lintegral_congr_ae he,lintegral_sub' ht.1 hi (.of_forall fun _ => measure_mono h),
    hs.2,ht.2,measure_sdiff h hm.nullMeasurableSet hf]

theorem HasMeanOn.disjoint_union {F : ℕ → Set X} (hd : Pairwise (Disjoint on F))
    (hm : ∀ n, MeasurableSet (F n)) (h : ∀ n, HasMeanOn P K (F n) (μ (F n))) :
    HasMeanOn P K (⋃ n, F n) (μ (⋃ n, F n)) := by
  have he (ν : Measure X) := measure_iUnion (μ := ν) hd hm
  unfold HasMeanOn
  simp_rw [he]
  exact ⟨AEMeasurable.tsum fun n => (h n).1,
    (lintegral_tsum fun n => (h n).1).trans (tsum_congr fun n => (h n).2)⟩

theorem HasMeanOn.increasing_union {F : ℕ → Set X} (hm : Monotone F)
    (h : ∀ n, HasMeanOn P K (F n) (μ (F n))) :
    HasMeanOn P K (⋃ n, F n) (μ (⋃ n, F n)) := by
  have he (ν : Measure X) := hm.measure_iUnion (μ := ν)
  unfold HasMeanOn
  simp_rw [he]
  refine ⟨AEMeasurable.iSup fun n => (h n).1,?_⟩
  rw [lintegral_iSup' (fun n => (h n).1) (.of_forall fun ω i j hij => measure_mono (hm hij))]
  exact iSup_congr fun n => (h n).2

end StationaryHorizon
