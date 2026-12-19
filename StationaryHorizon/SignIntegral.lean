import StationaryHorizon.SignInput

open MeasureTheory ProbabilityTheory PathLaws Set Filter
open scoped NNReal Topology

namespace StationaryHorizon

/-- Tanaka's stochastic integral on the canonical Wiener space.
The integrand is the negative sign. Its value at zero is immaterial
since the zero set has zero time measure almost surely. -/
def IsSignIntegral (T : ℝ≥0) (I : Iic T → WienerPath → ℝ) : Prop :=
  ∃ f : elementaryIntegralDomain pathFiltration T wiener,
    (∀ᵐ z ∂timeProbabilityMeasure T wiener, f.val z = signInput z) ∧
    IsContinuousBrownianIntegral (pathVector_brownian T) 0 f I

theorem signIntegral_exists (T : ℝ≥0) :
    ∃ I : Iic T → WienerPath → ℝ, IsSignIntegral T I ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ w ∂wiener, ∀ ε > (0:ℝ),
        ∀ᶠ n in atTop, ∀ u : Iic T,
          ‖tanakaTransform (TimePartition.uniform T (ns n)) Finset.univ w u - I u w‖ < ε := by
  let μ := timeProbabilityMeasure T wiener
  have : IsFiniteMeasure μ := by unfold μ timeProbabilityMeasure; infer_instance
  let H := fun n => tanakaStep (TimePartition.uniform T n)
  let v : ℕ → Lp ℝ 2 μ := fun n => ((H n).memLp_process_provider).toLp _
  have hv (n : ℕ) : ∀ᵐ z ∂μ, v n z = (H n).process z.1 z.2 :=
    ((H n).memLp_process_provider).coeFn_toLp
  let g := (signInput_mem T).toLp signInput
  have hg : ∀ᵐ z ∂μ, g z = signInput z := (signInput_mem T).coeFn_toLp
  have hl : Tendsto v atTop (𝓝 g) := by
    apply tendsto_L2_of_dominated_ae
    · intro n
      filter_upwards [hv n,hg,ae_timeProbabilityMeasure_mem_Ioc T wiener] with z he hz ht
      let u : Iic T := ⟨z.1,ht.2⟩
      obtain ⟨k,hk⟩ := (TimePartition.uniform T n).exists_cell u ht.1
      rw [he,hz,signInput,reverseSign_abs]
      change |(tanakaStep (TimePartition.uniform T n)).process u.val z.2| ≤ 1
      rw [tanakaStep_cell _ _ _ k hk,reverseSign_abs]
    · filter_upwards [ae_all_iff.mpr hv,hg,signInput_limit T] with z he hz hh
      rw [hz]
      exact hh.congr (fun n => (he n).symm)
  let f : elementaryIntegralDomain pathFiltration T wiener :=
    ⟨g,(mem_elementaryIntegralDomain_iff_provider g).mpr ⟨H,v,hv,hl⟩⟩
  obtain ⟨I,hI⟩ := exists_continuousBrownianIntegral_provider (pathVector_brownian T) 0 f
  obtain ⟨ns,hns,ha⟩ := hI.exists_uniform_elementary_approximation H v hv hl
  refine ⟨I,⟨f,hg,hI⟩,ns,hns,?_⟩
  filter_upwards [ha,DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw h0
  intro ε hε
  filter_upwards [hw ε hε] with n hn u
  rw [← tanakaStep_sum _ _ h0]
  exact hn u

end StationaryHorizon
