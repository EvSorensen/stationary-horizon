import StationaryHorizon.LeftArrivals
import StationaryHorizon.WindowKernel

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Disintegration of the Campbell measure over pairs (backward separation,
direction). This formulation uses the identity on all measurable sets. -/
def IsPairPalm (P : Measure Ω) (G : Ω → ℝ → PinnedPath)
    (Q : Kernel (ℝ × ℝ) WienerPair) : Prop :=
  ∀ ⦃S : Set ((ℝ × ℝ) × WienerPair)⦄, MeasurableSet S →
    (∫⁻ ω, leftArrivals (G ω) S ∂P) = (arrivalIntensity ⊗ₘ Q) S

theorem HorizonLaws.pair_constant_palm (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    IsPairPalm P G (Kernel.const _ independentRecords) := by
  intro S hs
  rw [Measure.compProd_const]
  exact (h.left_campbell hm hd hs).2

/-- Theorem 8.13 for arbitrary versions of the Palm probability kernel. -/
theorem HorizonLaws.pair_palm_unique (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {Q : Kernel (ℝ × ℝ) WienerPair} [IsMarkovKernel Q] (hq : IsPairPalm P G Q) :
    ∀ᵐ p ∂positivePlane, Q p = independentRecords := by
  have he : arrivalIntensity ⊗ₘ Q = arrivalIntensity ⊗ₘ Kernel.const _ independentRecords := by
    ext S hs
    exact (hq hs).symm.trans (h.pair_constant_palm hm hd hs)
  have hu := window_kernel_unique arrivalWindow arrivalWindow_finite arrivalWindow_cover
    (fun _ => arrivalBox_measurable _ _ _) he
  exact arrivalIntensity_equivalent.2.ae_le hu

/-- Every nontrivial jump simultaneously avoids any specified
null set of pairs of independent running maxima. -/
theorem HorizonLaws.no_null_pairs (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) {A : Set WienerPair}
    (hA : MeasurableSet A) (hz : independentRecords A = 0) :
    P {ω | ∃ d : ℝ, (∃ x, jumpProfile (G ω) d x ≠ 0) ∧
      (onsetMark (forwardJump (G ω) d),onsetMark (backwardJump (G ω) d)) ∈ A} = 0 := by
  have hs : MeasurableSet ((univ : Set (ℝ × ℝ)) ×ˢ A) := MeasurableSet.univ.prod hA
  obtain ⟨hm',he⟩ := h.left_campbell hm hd hs
  rw [Measure.prod_prod,hz,mul_zero] at he
  have hn : ∀ᵐ ω ∂P, ¬ ∃ d : ℝ, (∃ x, jumpProfile (G ω) d x ≠ 0) ∧
      (onsetMark (forwardJump (G ω) d),onsetMark (backwardJump (G ω) d)) ∈ A := by
    filter_upwards [(lintegral_eq_zero_iff' hm').mp he,h.jump_tails hm hd] with ω hw ht
    rintro ⟨d,hd',ha⟩
    have hb := backward_nonempty ((ht d).2 hd').2
    change leftArrivals (G ω) (univ ×ˢ A) = 0 at hw
    rw [leftArrivals,Measure.sum_apply _ hs,ENNReal.tsum_eq_zero] at hw
    have hh := hw d
    simp [hb,Measure.dirac_apply' _ hs,indicator,ha] at hh
  rw [ae_iff] at hn
  simpa only [not_not] using hn

end
end StationaryHorizon
