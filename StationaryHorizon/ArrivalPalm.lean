import StationaryHorizon.Campbell
import StationaryHorizon.WindowKernel

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Disintegration of the Campbell measure over pairs (separation,
direction). This formulation uses the identity on all measurable sets. -/
def IsArrivalPalm (P : Measure Ω) (G : Ω → ℝ → PinnedPath)
    (Q : Kernel (ℝ × ℝ) WienerPath) : Prop :=
  ∀ ⦃S : Set ((ℝ × ℝ) × WienerPath)⦄, MeasurableSet S →
    (∫⁻ ω, markedArrivals (G ω) S ∂P) = (arrivalIntensity ⊗ₘ Q) S

theorem HorizonLaws.constant_palm (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    IsArrivalPalm P G (Kernel.const _ (restartLaw 0)) := by
  intro S hs
  rw [Measure.compProd_const]
  exact (h.campbell hm hd hs).2

/-- Theorem 8.8 for arbitrary versions of the Palm probability kernel. -/
theorem HorizonLaws.palm_unique (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {Q : Kernel (ℝ × ℝ) WienerPath} [IsMarkovKernel Q] (hq : IsArrivalPalm P G Q) :
    ∀ᵐ p ∂positivePlane, Q p = restartLaw 0 := by
  have he : arrivalIntensity ⊗ₘ Q = arrivalIntensity ⊗ₘ Kernel.const _ (restartLaw 0) := by
    ext S hs
    exact (hq hs).symm.trans (h.constant_palm hm hd hs)
  have hu := window_kernel_unique arrivalWindow arrivalWindow_finite arrivalWindow_cover
    (fun _ => arrivalBox_measurable _ _ _) he
  exact arrivalIntensity_equivalent.2.ae_le hu

theorem mark_excluded {g : ℝ → PinnedPath} {A : Set WienerPath} (hA : MeasurableSet A)
    (hz : markedArrivals g (univ ×ˢ A) = 0) (ξ : ℝ)
    (hξ : (PositiveTimes (forwardJump g ξ)).Nonempty) :
    onsetMark (forwardJump g ξ) ∉ A := by
  intro ha
  rw [markedArrivals,jumpPoints_apply _ (MeasurableSet.univ.prod hA),
    ENNReal.tsum_eq_zero] at hz
  have hh := hz ξ
  simp [indicator,hξ,ha] at hh

/-- Theorem 8.9 simultaneously over the random set of all directions
with strictly positive forward jumps. -/
theorem HorizonLaws.no_null_marks (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) {A : Set WienerPath}
    (hA : MeasurableSet A) (hz : restartLaw 0 A = 0) :
    P {ω | ∃ ξ : ℝ, (PositiveTimes (forwardJump (G ω) ξ)).Nonempty ∧
      onsetMark (forwardJump (G ω) ξ) ∈ A} = 0 := by
  have hm' := (h.campbell hm hd (MeasurableSet.univ.prod hA)).1
  have he := h.marked_mean hm hd MeasurableSet.univ hA
  rw [hz,mul_zero] at he
  have hn := (lintegral_eq_zero_iff' hm').mp he
  have hh : ∀ᵐ ω ∂P, ¬ ∃ ξ : ℝ, (PositiveTimes (forwardJump (G ω) ξ)).Nonempty ∧
      onsetMark (forwardJump (G ω) ξ) ∈ A := by
    filter_upwards [hn] with ω hω
    rintro ⟨ξ,hξ,ha⟩
    exact mark_excluded hA (g := G ω) hω ξ hξ ha
  rw [ae_iff] at hh
  simpa only [not_not] using hh

end
end StationaryHorizon
