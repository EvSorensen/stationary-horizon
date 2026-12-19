import StationaryHorizon.ComparisonProbability

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace StationaryHorizon

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Identical marginals suffice for arbitrarily late successes of some
fixed test. No independence between observation times is needed. -/
theorem frequent_stationary_test {X : Ω → E} {Y : ℕ → Ω → E}
    (hm : ∀ t, Measurable (Y t)) (hl : ∀ t, IdentDistrib (Y t) X P P)
    {U : ℝ → Set E} (hu : ∀ n, MeasurableSet (U n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X ω ∈ U n) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∃ᶠ t in atTop, Y t ω ∈ U n := by
  let A (n N : ℕ) := ⋃ m ≥ N, Y m ⁻¹' U n
  have ha (n N : ℕ) : MeasurableSet (A n N) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hm m (hu n)
  have hb (n : ℕ) : Antitone (A n) := by
    intro i j hij ω hw
    obtain ⟨m,h,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨m,hij.trans h,hω⟩
  let B := ⋃ n : ℕ, ⋂ N : ℕ, A n N
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion fun n => MeasurableSet.iInter (ha n)
  have hbound (n : ℕ) : P (X ⁻¹' U n) ≤ P B := by
    refine le_trans ?_ (measure_mono (subset_iUnion (fun k => ⋂ N, A k N) n))
    refine ge_of_tendsto (tendsto_measure_iInter_atTop (μ := P)
      (fun i => (ha n i).nullMeasurableSet) (hb n) ⟨0,measure_ne_top _ _⟩) ?_
    exact .of_forall fun i => ((hl i).measure_mem_eq (hu n)).symm.le.trans
      (measure_mono (fun _ h => mem_iUnion₂.mpr ⟨i,le_rfl,h⟩))
  have hp := (probability_of_eventually (P := P) (A := fun r => X ⁻¹' U r) he).comp
    tendsto_natCast_atTop_atTop
  have hfull := le_of_tendsto hp (Eventually.of_forall hbound)
  have hmem : ∀ᵐ ω ∂P, ω ∈ B := by
    rw [ae_iff]
    change P Bᶜ = 0
    rw [measure_compl hB (measure_ne_top _ _),measure_univ,tsub_eq_zero_of_le hfull]
  filter_upwards [hmem] with ω hω
  obtain ⟨n,hn⟩ := mem_iUnion.mp hω
  refine ⟨n,frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp (mem_iInter.mp hn N)
  exact ⟨i,hi,hw⟩

end StationaryHorizon
