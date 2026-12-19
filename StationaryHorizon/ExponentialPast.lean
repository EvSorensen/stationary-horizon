import StationaryHorizon.NegativeMaximum

open Filter MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)

def driftValues (ξ : ℝ) (w : Paths) := range (fun u => w u + -ξ/2*(u:ℝ))

def maximumPast (ξ : ℝ) (w : Paths) := max 0 (sSup (driftValues ξ w))

theorem measurable_driftBound (ξ z : ℝ) :
    MeasurableSet {w : Paths | ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ z} := by
  have h (u : ℝ≥0) : IsClosed {w : Paths | w u + -ξ/2*(u:ℝ) ≤ z} :=
    isClosed_le ((continuous_eval_const u).add continuous_const) continuous_const
  simp only [ofPred_forall]
  exact (isClosed_iInter h).measurableSet

theorem measurable_driftBdd (ξ : ℝ) : MeasurableSet {w | BddAbove (driftValues ξ w)} := by
  have he : {w | BddAbove (driftValues ξ w)} =
      ⋃ n : ℕ, {w : Paths | ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ n} := by
    ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨n,hn⟩ := exists_nat_gt b
      exact ⟨n, fun u => (hb (mem_range_self u)).trans hn.le⟩
    · rintro ⟨n,hn⟩
      refine ⟨(n:ℝ), ?_⟩
      rintro _ ⟨u,rfl⟩
      exact hn u
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurable_driftBound _ _

theorem maximumPast_le {ξ z : ℝ} {w : Paths} (hb : BddAbove (driftValues ξ w)) (hz : 0 ≤ z) :
    maximumPast ξ w ≤ z ↔ ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ z := by
  rw [maximumPast, max_le_iff, and_iff_right hz, csSup_le_iff hb (range_nonempty _)]
  constructor
  · exact fun h u => h _ (mem_range_self u)
  · rintro h _ ⟨u,rfl⟩
    exact h u

theorem measurable_maximumPast (ξ : ℝ) : Measurable (maximumPast ξ) := by
  apply measurable_of_Iic
  intro z
  by_cases hz : 0 ≤ z
  · have he : maximumPast ξ ⁻¹' Iic z =
        {w | BddAbove (driftValues ξ w)}ᶜ ∪ {w : Paths | ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ z} := by
      ext w
      by_cases hb : BddAbove (driftValues ξ w)
      · simp only [mem_preimage, mem_Iic, maximumPast_le hb hz, mem_union, mem_compl_iff,
          mem_ofPred_eq, hb, not_true, false_or]
      · simp [maximumPast, hb, hz]
    rw [he]
    exact (measurable_driftBdd ξ).compl.union (measurable_driftBound _ _)
  · have he : maximumPast ξ ⁻¹' Iic z = ∅ :=
      eq_empty_of_forall_notMem fun w h => hz ((le_max_left 0 (sSup (driftValues ξ w))).trans h)
    rw [he]
    exact MeasurableSet.empty

theorem drift_bdd_ae {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ w ∂wiener, BddAbove (driftValues ξ w) := by
  have ht := tendsto_cdf_atTop (expMeasure ξ)
  have hp : wiener.real {w | BddAbove (driftValues ξ w)} = 1 := by
    refine le_antisymm measureReal_le_one (le_of_tendsto ht ?_)
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [cdf_expMeasure_eq hξ, ite_eq_left hz, ← wiener_negative_drift hξ hz]
    refine measureReal_mono ?_
    intro w hw
    refine ⟨z, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact hw u
  rw [ae_iff]
  change wiener {w | BddAbove (driftValues ξ w)}ᶜ = 0
  rw [measure_compl (measurable_driftBdd ξ) (measure_ne_top _ _), measure_univ]
  have he := congrArg ENNReal.ofReal hp
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at he
  rw [he, tsub_self]

theorem maximumPast_law {ξ : ℝ} (hξ : 0 < ξ) :
    HasLaw (maximumPast ξ) (expMeasure ξ) wiener := by
  have hm := measurable_maximumPast ξ
  have hexp : IsProbabilityMeasure (expMeasure ξ) := isProbabilityMeasure_expMeasure hξ
  have hmap : IsProbabilityMeasure (wiener.map (maximumPast ξ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext z
  rw [cdf_expMeasure_eq hξ, cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  split_ifs with hz
  · rw [← wiener_negative_drift hξ hz, measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [drift_bdd_ae hξ] with w hw
    exact propext (maximumPast_le hw hz)
  · have he : maximumPast ξ ⁻¹' Iic z = ∅ :=
      eq_empty_of_forall_notMem fun w h => hz ((le_max_left 0 (sSup (driftValues ξ w))).trans h)
    rw [he, measure_empty, ENNReal.toReal_zero]

end
end StationaryHorizon
