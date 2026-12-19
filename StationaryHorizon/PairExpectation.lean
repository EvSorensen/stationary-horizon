import StationaryHorizon.PairGrid

open MeasureTheory PathLaws PathLaws.Queues Set
open scoped NNReal ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {A B : Set WienerPath} {a b : ℝ}

theorem HorizonLaws.pairCell_mean (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (t : ℝ≥0)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hab : a < b) :
    (∫⁻ ω, pairCell (G ω) t B A a b ∂P) =
      (∫⁻ ω, cellMark (G ω) t A a b ∂P) * restartLaw (2*(b-a)) B := by
  have hL := onsetMark_measurable.comp (leftIncrement_measurable.comp ((hm a).prodMk (hm b)))
  have hR := rightIncrement_measurable.comp ((hm a).prodMk (hm b))
  have hs : MeasurableSet {ω | rightIncrement (G ω a) (G ω b) ∈ cellTest t A} :=
    hR (cellTest_measurable t hA)
  have he : (fun ω => cellMark (G ω) t A a b) =
      {ω | rightIncrement (G ω a) (G ω b) ∈ cellTest t A}.indicator
        (fun _ => (1:ℝ≥0∞)) := by
    funext ω
    unfold cellMark
    simp only [indicator,mem_ofPred_eq]
    by_cases hh : rightIncrement (G ω a) (G ω b) ∈ cellTest t A
    · rw [ite_eq_left ((mem_cellTest _ _ _ _).mp hh),ite_eq_left hh]
    · rw [ite_eq_right (mt (mem_cellTest _ _ _ _).mpr hh),ite_eq_right hh]
  have he' : (∫⁻ ω, cellMark (G ω) t A a b ∂P) =
      P {ω | rightIncrement (G ω a) (G ω b) ∈ cellTest t A} := by
    rw [he]
    exact lintegral_indicator_one hs
  rw [he']
  exact (lintegral_indicator_one (μ := P) (hs.inter (hL hB))).trans
    (h.past_factor hab (cellTest_measurable t hA) hB)

theorem HorizonLaws.pairGrid_mean (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (t : ℝ≥0)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (n : ℕ) (hab : a < b) :
    (∫⁻ ω, pairGrid (G ω) t B A n a b ∂P) =
      (∫⁻ ω, markGrid (G ω) t A n a b ∂P) * restartLaw (2*((b-a)/2^n)) B := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,div_one]
    exact h.pairCell_mean hm t hB hA hab
  | succ n ih =>
    simp only [pairGrid,markGrid]
    rw [lintegral_add_left (measurable_pairGrid hm t hB hA n a _) _,
      lintegral_add_left (measurable_markGrid hm t hA n a _) _,
      ih (show a < (a+b)/2 by linarith),ih (show (a+b)/2 < b by linarith),
      show ((a+b)/2-a)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,
      show (b-(a+b)/2)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,add_mul]

end StationaryHorizon
