import StationaryHorizon.PairedMean

open MeasureTheory MeasurableSpace PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def pairTests := image2 (· ×ˢ ·) {S | MarkTest S} {S | MarkTest S}

def pairedTests := image2 (· ×ˢ ·) arrivalBoxes pairTests

def independentRecords := (restartLaw 0).prod (restartLaw 0)

instance : IsProbabilityMeasure independentRecords := by unfold independentRecords; infer_instance

theorem pairedTests_generate :
    (inferInstance : MeasurableSpace ((ℝ × ℝ) × WienerPair)) = generateFrom pairedTests := by
  have h₁ : IsCountablySpanning arrivalBoxes :=
    ⟨arrivalWindow,arrivalWindow_mem,arrivalWindow_cover⟩
  have h₂ : IsCountablySpanning {S | MarkTest S} :=
    ⟨fun _ => univ,fun _ => MarkTest.all,eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  have h₃ : IsCountablySpanning pairTests :=
    ⟨fun _ => univ,fun _ => ⟨_,MarkTest.all,_,MarkTest.all,univ_prod_univ⟩,
      eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  exact (generateFrom_eq_prod arrivalBoxes_generate.symm
    (generateFrom_eq_prod markTest_generate.symm markTest_generate.symm h₂ h₂) h₁ h₃).symm

theorem paired_nonpos (g : ℝ → PinnedPath) {t : ℝ} (ht : t ≤ 0)
    (a b : ℝ) {B A : Set WienerPath} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    pairedArrivals g (pairBox t a b B A) = 0 := by
  rw [pairedArrivals,jumpPoints_apply _ (pairBox_measurable _ _ _ hB hA)]
  refine Eq.trans (tsum_congr (g := fun _ : ℝ => (0:ENNReal)) ?_) tsum_zero
  intro ξ
  exact indicator_of_notMem (fun h => (not_lt_of_ge
    (ht.trans (onset (forwardJump g ξ)).2)) h.2.1.1) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.paired_test_mean (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (t : ℝ) {a b : ℝ} (hab : a < b)
    {B A : Set WienerPath} (hB : MarkTest B) (hA : MarkTest A) :
    HasMeanOn P (pairedArrivals ∘ G) (pairBox t a b B A)
      (arrivalIntensity (arrivalBox t a b) * (restartLaw 0 B * restartLaw 0 A)) := by
  rcases le_or_gt t 0 with ht|ht
  · simp [HasMeanOn,paired_nonpos _ ht _ _ hB.measurable hA.measurable,arrivalIntensity_nonpos ht]
  have he := h.paired_box_factor (t := ⟨t,ht.le⟩) hm hd ht hab hB hA
  exact he

set_option maxHeartbeats 600000 in
theorem HorizonLaws.paired_campbell (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {S : Set ((ℝ × ℝ) × WienerPair)} (hs : MeasurableSet S) :
    HasMeanOn P (pairedArrivals ∘ G) S ((arrivalIntensity.prod independentRecords) S) := by
  have hp := arrivalBoxes_pi.prod (markTest_pi.prod markTest_pi)
  have hu : univ ∈ pairTests := ⟨_,MarkTest.all,_,MarkTest.all,univ_prod_univ⟩
  refine mean_from_generator pairedTests_generate hp ?_
    (fun n => arrivalWindow n ×ˢ univ) (fun n => ⟨_,arrivalWindow_mem n,_,hu,rfl⟩)
    ?_ ?_ ?_ hs
  · rintro _ ⟨_,⟨_,⟨t,rfl⟩,_,⟨a,b,hab,rfl⟩,rfl⟩,_,⟨B,hB,A,hA,rfl⟩,rfl⟩
    rw [Measure.prod_prod,independentRecords,Measure.prod_prod]
    exact h.paired_test_mean hm hd t hab hB hA
  · intro n
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact arrivalWindow_finite n
  · exact fun _ _ hij => prod_mono (arrivalWindow_mono hij) (Subset.refl _)
  · rw [← iUnion_prod_const,arrivalWindow_cover,univ_prod_univ]

end
end StationaryHorizon
