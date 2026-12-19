import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μ : Measure Ω} {Y : ℕ → Ω → X} {P : ℕ → ProbabilityMeasure X}
    {Q : ProbabilityMeasure X}

/-- At a support point of a weak limit, each open neighborhood can be
reached while avoiding any fixed finite list of vanishing errors. -/
private theorem support_neighborhood (hm : ∀ n, AEMeasurable (Y n) μ)
    (hp : ∀ n, μ.map (Y n) = (P n).toMeasure) (hq : Tendsto P atTop (𝓝 Q))
    {bad : I → ℕ → Set Ω} (hb : ∀ i, Tendsto (fun n => μ (bad i n)) atTop (𝓝 0))
    {x : X} (hx : x ∈ Q.toMeasure.support) (U : Set X) (hu : U ∈ 𝓝 x)
    (S : Finset I) (m : ℕ) :
    ∃ n ≥ m, ∃ ω, Y n ω ∈ U ∧ ∀ i ∈ S, ω ∉ bad i n := by
  obtain ⟨G,hG,ho,hxG⟩ := mem_nhds_iff.mp hu
  have hpos := (Measure.mem_support_iff_forall x).mp hx G (ho.mem_nhds hxG)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hpos
  have he := eventually_lt_of_lt_liminf
    (hδ'.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq ho))
  have ht : Tendsto (fun n => ∑ i ∈ S, μ (bad i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun i _ => hb i)
  obtain ⟨n,hn,hp',hs⟩ := ((eventually_ge_atTop m).and
    (he.and (ht.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨n,hn,?_⟩
  rw [← hp n, Measure.map_apply_of_aemeasurable (hm n) ho.measurableSet] at hp'
  by_contra h
  have hsub : Y n ⁻¹' G ⊆ ⋃ i ∈ S, bad i n := by
    intro ω hω
    by_contra hn'
    exact h ⟨ω,hG hω,fun i hi hbad => hn' (mem_biUnion hi hbad)⟩
  exact (not_lt.mpr ((measure_mono hsub).trans
    (measure_biUnion_finset_le S (fun i => bad i n)))) (hs.trans hp')

/-- A countable family of errors converging in probability can be avoided
along a point-dependent sequence. No measurable choice of approximations
is needed for a pathwise conclusion. -/
theorem support_approximation [SecondCountableTopology X] [Countable I] (hm : ∀ n, AEMeasurable (Y n) μ)
    (hp : ∀ n, μ.map (Y n) = (P n).toMeasure) (hq : Tendsto P atTop (𝓝 Q))
    {bad : I → ℕ → Set Ω} (hb : ∀ i, Tendsto (fun n => μ (bad i n)) atTop (𝓝 0)) :
    ∀ᵐ x ∂Q.toMeasure, ∃ (φ : ℕ → ℕ) (ω : ℕ → Ω), Tendsto φ atTop atTop ∧
      Tendsto (fun n => Y (φ n) (ω n)) atTop (𝓝 x) ∧
      ∀ i, ∀ᶠ n in atTop, ω n ∉ bad i (φ n) := by
  classical
  filter_upwards [Measure.support_mem_ae (μ := Q.toMeasure)] with x hx
  obtain ⟨U,hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨S,hS⟩ := (atTop : Filter (Finset I)).exists_seq_tendsto
  choose φ hφ ω hω he using fun m =>
    support_neighborhood hm hp hq hb hx (U m) (hU.mem m) (S m) m
  refine ⟨φ,ω,tendsto_atTop_mono hφ tendsto_id, hU.tendsto hω,?_⟩
  intro i
  filter_upwards [hS.eventually (eventually_ge_atTop {i})] with n hn
  exact he n i (hn (Finset.mem_singleton_self i))

end StationaryHorizon
