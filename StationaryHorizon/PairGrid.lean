import StationaryHorizon.PairFactor
import StationaryHorizon.MarkExpectation

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

def cellTest (t : ℝ≥0) (A : Set WienerPath) : Set WienerPath :=
  {w | w t ≠ 0 ∧ onsetMark w ∈ A}

theorem cellTest_measurable (t : ℝ≥0) {A : Set WienerPath} (hA : MeasurableSet A) :
    MeasurableSet (cellTest t A) :=
  ((ContinuousMap.measurable_eval t) (measurableSet_singleton (0:ℝ))).compl.inter
    (onsetMark_measurable hA)

theorem mem_cellTest (t : ℝ≥0) (A : Set WienerPath) (p q : PinnedPath) :
    rightIncrement p q ∈ cellTest t A ↔
      p t ≠ q t ∧ onsetMark (rightIncrement p q) ∈ A :=
  and_congr (show q t - p t ≠ 0 ↔ p t ≠ q t by rw [sub_ne_zero,ne_comm]) Iff.rfl

def pairCell (g : ℝ → PinnedPath) (t : ℝ≥0) (B A : Set WienerPath) (a b : ℝ) : ℝ≥0∞ :=
  {f : ℝ → PinnedPath | rightIncrement (f a) (f b) ∈ cellTest t A ∧
    onsetMark (leftIncrement (f a) (f b)) ∈ B}.indicator (fun _ => 1) g

def pairGrid (g : ℝ → PinnedPath) (t : ℝ≥0) (B A : Set WienerPath) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0, a, b => pairCell g t B A a b
  | n+1, a, b => pairGrid g t B A n a ((a+b)/2) + pairGrid g t B A n ((a+b)/2) b

theorem pairCell_eq (g : ℝ → PinnedPath) (t : ℝ≥0) (B A : Set WienerPath) (a b : ℝ) :
    pairCell g t B A a b =
      B.indicator (fun _ => (1:ℝ≥0∞)) (onsetMark (leftIncrement (g a) (g b))) *
        cellMark g t A a b := by
  classical
  unfold pairCell cellMark
  simp only [indicator, mem_ofPred_eq]
  rw [mem_cellTest]
  by_cases hb : onsetMark (leftIncrement (g a) (g b)) ∈ B <;> simp [hb]

theorem pairGrid_le (g : ℝ → PinnedPath) (t : ℝ≥0) (B A : Set WienerPath) (n : ℕ)
    (a b : ℝ) : pairGrid g t B A n a b ≤ markGrid g t A n a b := by
  induction n generalizing a b with
  | zero =>
    rw [pairGrid,markGrid,pairCell_eq]
    by_cases hb : onsetMark (leftIncrement (g a) (g b)) ∈ B <;> simp [hb]
  | succ n ih =>
    rw [pairGrid,markGrid]
    exact add_le_add (ih _ _) (ih _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {B A : Set WienerPath}

theorem measurable_pairGrid (hm : ∀ t, Measurable (fun ω => G ω t)) (t : ℝ≥0)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (n : ℕ) (a b : ℝ) :
    Measurable (fun ω => pairGrid (G ω) t B A n a b) := by
  induction n generalizing a b with
  | zero =>
    have hL := onsetMark_measurable.comp (leftIncrement_measurable.comp ((hm a).prodMk (hm b)))
    have hR := rightIncrement_measurable.comp ((hm a).prodMk (hm b))
    exact measurable_const.indicator ((hR (cellTest_measurable t hA)).inter (hL hB))
  | succ n ih => exact (ih _ _).add (ih _ _)

end
end StationaryHorizon
