import StationaryHorizon.BoxFactor

open MeasureTheory MeasurableSpace PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal NNReal

namespace StationaryHorizon

noncomputable section

instance : SigmaFinite arrivalIntensity :=
  ⟨⟨⟨arrivalWindow,fun _ => trivial,fun n => lt_top_iff_ne_top.mpr (arrivalWindow_finite n),
    arrivalWindow_cover⟩⟩⟩

def markedTests := image2 (· ×ˢ ·) arrivalBoxes {S | MarkTest S}

theorem markedTests_generate : (inferInstance : MeasurableSpace ((ℝ × ℝ) × WienerPath)) =
    generateFrom markedTests := by
  have h₁ : IsCountablySpanning arrivalBoxes :=
    ⟨arrivalWindow,arrivalWindow_mem,arrivalWindow_cover⟩
  have h₂ : IsCountablySpanning {S | MarkTest S} :=
    ⟨fun _ => univ,fun _ => MarkTest.all,eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  exact (generateFrom_eq_prod arrivalBoxes_generate.symm markTest_generate.symm h₁ h₂).symm

theorem marked_nonpos (g : ℝ → PinnedPath) {t : ℝ} (ht : t ≤ 0)
    (a b : ℝ) (A : Set WienerPath) :
    markedArrivals g (markedBox t a b A) = 0 := by
  refine measure_mono_null (prod_mono (Subset.refl (arrivalBox t a b)) (subset_univ A)) ?_
  rw [markedArrivals_fst (arrivalBox_measurable _ _ _),arrivals_nonpos g ht]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

set_option maxHeartbeats 600000 in
/-- The Campbell measure, including the entire restarted path as a
mark, is a product. This extends the identity of Lemma 8.7 from open
rectangles and arbitrary path events to every Borel set. -/
theorem HorizonLaws.campbell (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {S : Set ((ℝ × ℝ) × WienerPath)} (hs : MeasurableSet S) :
    HasMeanOn P (markedArrivals ∘ G) S ((arrivalIntensity.prod (restartLaw 0)) S) := by
  refine mean_from_generator markedTests_generate (arrivalBoxes_pi.prod markTest_pi) ?_
    (fun n => arrivalWindow n ×ˢ univ) (fun n => ⟨_,arrivalWindow_mem n,_,MarkTest.all,rfl⟩)
    ?_ ?_ ?_ hs
  · rintro _ ⟨_,⟨_,⟨t,rfl⟩,_,⟨a,b,hab,rfl⟩,rfl⟩,A,hA,rfl⟩
    rw [Measure.prod_prod]
    change HasMeanOn _ _ (markedBox t a b A) (arrivalIntensity (arrivalBox t a b) * restartLaw 0 A)
    rcases le_or_gt t 0 with ht|ht
    · simp [HasMeanOn,marked_nonpos _ ht,arrivalIntensity_nonpos ht]
    have he := h.box_factor (t := ⟨t,ht.le⟩) (A := A) hm hd ht hab hA
    exact he
  · intro n
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact arrivalWindow_finite n
  · exact fun _ _ hij => prod_mono (arrivalWindow_mono hij) (Subset.refl _)
  · rw [← iUnion_prod_const,arrivalWindow_cover,univ_prod_univ]

theorem HorizonLaws.marked_mean (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) {A : Set WienerPath} (hA : MeasurableSet A) :
    (∫⁻ ω, markedArrivals (G ω) (R ×ˢ A) ∂P) = arrivalIntensity R * restartLaw 0 A :=
  (h.campbell hm hd (hR.prod hA)).2.trans (by rw [Measure.prod_prod])

end
end StationaryHorizon
