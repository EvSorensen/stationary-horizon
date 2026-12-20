module

public import StationaryHorizon.Law

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

theorem finite_convergence {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun k ω => X k ω i) atTop (fun ω => Y ω i)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  let B (i : ι) (k : ℕ) := {ω | δ ≤ dist (X k ω i) (Y ω i)}
  have ht : Tendsto (fun k => ∑ i, P (B i k)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := fun i k => P (B i k)) (a := fun _ => (0 : ℝ≥0∞))
        Finset.univ fun i _ => tendstoInMeasure_iff_dist.mp (h i) δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun k => (measure_mono ?_).trans
      (measure_iUnion_fintype_le P (fun i => B i k)))
  intro ω hw
  by_contra hn
  exact (not_lt_of_ge hw) ((dist_pi_lt_iff hδ).mpr fun i =>
    lt_of_not_ge fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩))

/-- A joint law of differences passes to the limit even when the two
uncentered vectors are only known to converge separately in probability. -/
theorem difference_law_limit [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ι → ℝ} {U V Z : Ω → ι → ℝ}
    (hx : TendstoInMeasure P X atTop U) (hy : TendstoInMeasure P Y atTop V)
    (h : ∀ᶠ k in atTop, IdentDistrib (fun ω => X k ω - Y k ω) Z P P) :
    IdentDistrib (fun ω => U ω - V ω) Z P P := by
  obtain ⟨u, hu, he⟩ := hx.exists_seq_tendsto_ae
  obtain ⟨v, hv, he'⟩ := (hy.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hu.tendsto_atTop.comp hv.tendsto_atTop).eventually h)
  refine law_limit (fun k => hN (k+N) (Nat.le_add_left _ _)) ?_
  filter_upwards [he, he'] with ω h₁ h₂
  exact ((h₁.comp hv.tendsto_atTop).sub h₂).comp (tendsto_add_atTop_nat N)

end StationaryHorizon
