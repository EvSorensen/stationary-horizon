import StationaryHorizon.LinearExit
import Mathlib.Probability.IdentDistrib

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Transfer a local comparison through an invariant law. For fixed n, comparison
eventually holds pathwise. The test on the stationary output succeeds with high
probability as n grows, uniformly in the choice of the observation time. -/
theorem stationary_comparison {X : Ω → E} {Y : ℝ → Ω → E}
    (hl : ∀ᶠ t in atTop, IdentDistrib (Y t) X P P)
    {U : ℝ → Set E} (hm : ∀ n, MeasurableSet (U n))
    (hu : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X ω ∈ U n)
    {A : ℝ → ℝ → Set Ω} (ha : ∀ n, ∀ᵐ ω ∂P, ∀ᶠ t in atTop, ω ∈ A n t)
    {B : ℝ → Set Ω}
    (hc : ∀ n, ∀ᶠ t in atTop, ∀ᵐ ω ∂P, ω ∈ A n t → Y t ω ∈ U n → ω ∈ B t) :
    Tendsto (fun t => P (B t)) atTop (𝓝 1) := by
  have real_limit {D : ℝ → Set Ω} (h : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, ω ∈ D t) :
      Tendsto (fun t => P.real (D t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Measure.real,ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp (probability_of_eventually h)
  have h₁ := real_limit (D := fun n => X ⁻¹' U n) hu
  have ht : Tendsto (fun t => P.real (B t)) atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨n,hn⟩ := (h₁.eventually (lt_mem_nhds hb)).exists
      have h₂ := real_limit (ha n)
      filter_upwards [hl,hc n,h₂.eventually
          (lt_mem_nhds (show b + (1 - P.real (X ⁻¹' U n)) < 1 by linarith))] with t ht he hp
      have hs : A n t ≤ᵐ[P] B t ∪ (Y t ⁻¹' (U n)ᶜ) := by
        filter_upwards [he] with ω hw hω
        exact or_iff_not_imp_left.mpr fun hbad hu' => hbad (hw hω hu')
      have h₃ := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
        (measureReal_union_le (μ := P) (B t) (Y t ⁻¹' (U n)ᶜ))
      have heq : P.real (Y t ⁻¹' (U n)ᶜ) = 1 - P.real (X ⁻¹' U n) := by
        rw [Measure.real,ht.measure_mem_eq (hm n).compl,← Measure.real,preimage_compl,
          measureReal_compl₀ (ht.aemeasurable_snd.nullMeasurableSet_preimage (hm n)),
          probReal_univ]
      rw [heq] at h₃
      change P.real (A n t) ≤ _ at h₃
      linarith
    · intro b hb
      exact .of_forall fun t =>
        ((measureReal_mono (μ := P) (subset_univ (B t))).trans_eq probReal_univ).trans_lt hb
  simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _),ENNReal.ofReal_one]
    using (ENNReal.continuous_ofReal.tendsto _).comp ht

end StationaryHorizon
