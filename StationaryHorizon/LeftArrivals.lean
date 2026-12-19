import StationaryHorizon.PairedCampbell

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

def leftArrivals (g : ℝ → PinnedPath) : Measure ((ℝ × ℝ) × WienerPair) := by
  classical
  exact Measure.sum fun d : ℝ =>
    if (PositiveTimes (backwardJump g d)).Nonempty then
      Measure.dirac (((onset (backwardJump g d) : ℝ),d),
        onsetMark (forwardJump g d),onsetMark (backwardJump g d)) else 0

def flipDirection : (ℝ × ℝ) × WienerPair → (ℝ × ℝ) × WienerPair :=
  Prod.map (Prod.map id Neg.neg) id

theorem flipDirection_preserves : MeasurePreserving flipDirection
    (arrivalIntensity.prod independentRecords) (arrivalIntensity.prod independentRecords) :=
  ((MeasurePreserving.id ((volume.restrict (Ioi (0:ℝ))).withDensity separationDensity)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).prod (MeasurePreserving.id _)

theorem leftArrivals_reflect {g f : ℝ → PinnedPath}
    (hv : ∀ d x, jumpProfile f d x = -jumpProfile g (-d) (-x))
    {S : Set ((ℝ × ℝ) × WienerPair)} (hs : MeasurableSet S) :
    leftArrivals g S = pairedArrivals f (flipDirection ⁻¹' S) := by
  classical
  have hs' := flipDirection_preserves.measurable hs
  rw [leftArrivals,Measure.sum_apply _ hs,pairedArrivals,jumpPoints_apply _ hs']
  refine (tsum_congr ?_).trans ((Equiv.neg ℝ).tsum_eq _)
  intro d
  have hr : forwardJump f (-d) = backwardJump g d := by
    ext t
    change jumpProfile f (-d) t = -jumpProfile g d (-t)
    rw [hv,neg_neg]
  have hl : backwardJump f (-d) = forwardJump g d := by
    ext t
    change -jumpProfile f (-d) (-t) = jumpProfile g d t
    rw [hv,neg_neg,neg_neg,neg_neg]
  by_cases hj : (PositiveTimes (backwardJump g d)).Nonempty <;>
    simp [Equiv.neg_apply,hr,hl,hj,Measure.dirac_apply' _ hs,indicator,flipDirection]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.left_campbell (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {S : Set ((ℝ × ℝ) × WienerPair)} (hs : MeasurableSet S) :
    HasMeanOn P (leftArrivals ∘ G) S ((arrivalIntensity.prod independentRecords) S) := by
  obtain ⟨H,hH,hm',hd',he⟩ := h.reflect_jumps hm hd
  have hh := hH.paired_campbell hm' hd' (flipDirection_preserves.measurable hs)
  have ha : (fun ω => pairedArrivals (H ω) (flipDirection ⁻¹' S)) =ᵐ[P]
      (fun ω => leftArrivals (G ω) S) :=
    he.mono fun _ hv => (leftArrivals_reflect hv hs).symm
  exact ⟨hh.1.congr ha,(lintegral_congr_ae ha.symm).trans
    (hh.2.trans (flipDirection_preserves.measure_preimage hs.nullMeasurableSet))⟩

end
end StationaryHorizon
