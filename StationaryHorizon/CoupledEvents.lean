import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory
open scoped Topology

namespace StationaryHorizon

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated]

/-- Two varying events that eventually agree sample by sample have
asymptotically equal probabilities, even if neither event converges. -/
theorem coupled_event_limit {A B : ι → Set Ω}
    (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ω ∈ A i ↔ ω ∈ B i) :
    Tendsto (fun i => μ.real (A i) - μ.real (B i)) l (𝓝 0) := by
  let f := fun i ω => (A i).indicator (1 : Ω → ℝ) ω - (B i).indicator (1 : Ω → ℝ) ω
  have hi (i) : ∫ ω, f i ω ∂μ = μ.real (A i) - μ.real (B i) := by
    unfold f
    rw [integral_sub ((integrable_const _).indicator (ha i)) ((integrable_const _).indicator (hb i)),
      integral_indicator_one (ha i),integral_indicator_one (hb i)]
  have ht : Tendsto (fun i => ∫ ω, f i ω ∂μ) l (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
      (.of_forall fun i => ?_) (.of_forall fun i => .of_forall fun ω => ?_) (integrable_const _) ?_
    · exact ((measurable_const.indicator (ha i)).sub
        (measurable_const.indicator (hb i))).aestronglyMeasurable
    · by_cases h₁ : ω ∈ A i <;> by_cases h₂ : ω ∈ B i <;>
        norm_num [f,indicator,h₁,h₂]
    · filter_upwards [h] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with i he
      by_cases hmem : ω ∈ A i
      · simp [f,hmem,he.mp hmem]
      · simp [f,hmem,mt he.mpr hmem]
  simpa only [hi,integral_zero] using ht

end StationaryHorizon
