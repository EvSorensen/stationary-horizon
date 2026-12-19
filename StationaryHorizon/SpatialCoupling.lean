import StationaryHorizon.ZoomField
import StationaryHorizon.CoupledEvents

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField}

/-- The coupling required in Lemma B.3. All the copies agree with the
central landscape in their respective windows for one random duration. -/
structure SpatialCoupling (P : ProbabilityMeasure LandscapeField) (Q : Measure Ω)
    (L : Ω → LandscapeField) {k : ℕ} (W : Fin k → Ω → LandscapeField) : Prop where
  center : MeasurePreserving L Q P.toMeasure
  copies : ∀ i, MeasurePreserving (W i) Q P.toMeasure
  independent : iIndepFun W Q
  agree : ∀ᵐ ω ∂Q, ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin k,
    WindowAgreement (L ω) (W i ω) (i.val+1) ε

theorem window_observation {c ε : ℝ} {g h : LandscapeField} (he : 0 < ε)
    (hw : WindowAgreement g h c ε) {A : Set LandscapeField} (ha : A ∈ landscapeCylinders) :
    ∀ᶠ q : ℝ in atTop, zoomField c q g ∈ A ↔ zoomField c q h ∈ A := by
  obtain ⟨I,B,_,rfl⟩ := ha
  have hu : ∀ᶠ q : ℝ in atTop, ∀ i : I, zoomField c q g i.val = zoomField c q h i.val :=
    eventually_all.mpr fun i => (zoom_point c he i.val).mono fun _ hi => hi g h hw
  filter_upwards [hu] with q hq
  have heq : observeField I (zoomField c q g) = observeField I (zoomField c q h) := funext hq
  simp only [mem_preimage,heq]

theorem SpatialCoupling.decorrelate {L : Ω → LandscapeField} {W : Fin 2 → Ω → LandscapeField}
    (hc : SpatialCoupling P Q L W) (hp : IsDirectedLandscapeLaw P)
    {A B : Set LandscapeField} (ha : A ∈ landscapeCylinders) (hb : B ∈ landscapeCylinders) :
    Tendsto (fun q : ℝ => P.toMeasure.real (A ∩ moveField (q^2) 0 0 ⁻¹' B)) atTop
      (𝓝 (P.toMeasure.real A * P.toMeasure.real B)) := by
  have hA := landscapeCylinders_measurable A ha
  have hB := landscapeCylinders_measurable B hb
  let E := fun q => (zoomField 1 q ∘ L) ⁻¹' A ∩ (zoomField 2 q ∘ L) ⁻¹' B
  let F := fun q => (zoomField 1 q ∘ W 0) ⁻¹' A ∩ (zoomField 2 q ∘ W 1) ⁻¹' B
  have hE (q) : MeasurableSet (E q) :=
    (((zoom_preserving hp 1 q).comp hc.center).measurable hA).inter
      (((zoom_preserving hp 2 q).comp hc.center).measurable hB)
  have hF (q) : MeasurableSet (F q) :=
    (((zoom_preserving hp 1 q).comp (hc.copies 0)).measurable hA).inter
      (((zoom_preserving hp 2 q).comp (hc.copies 1)).measurable hB)
  have he : ∀ᵐ ω ∂Q, ∀ᶠ q in atTop, ω ∈ E q ↔ ω ∈ F q := by
    filter_upwards [hc.agree] with ω hw
    obtain ⟨ε,hε,hg⟩ := hw
    have h₀ : WindowAgreement (L ω) (W 0 ω) 1 ε := by simpa using hg 0
    have h₁ : WindowAgreement (L ω) (W 1 ω) 2 ε := by
      have hx := hg 1
      norm_num at hx
      exact hx
    filter_upwards [window_observation hε h₀ ha,window_observation hε h₁ hb] with q hl hr
    exact and_congr hl hr
  have h₁ (q) : Q.real (F q) = P.toMeasure.real A * P.toMeasure.real B := by
    have hi := (hc.independent.indepFun (show (0:Fin 2) ≠ 1 by decide)).comp
      (zoom_preserving hp 1 q).measurable (zoom_preserving hp 2 q).measurable
    unfold F Measure.real
    rw [hi.measure_inter_preimage_eq_mul A B hA hB,
      ((zoom_preserving hp 1 q).comp (hc.copies 0)).measure_preimage hA.nullMeasurableSet,
      ((zoom_preserving hp 2 q).comp (hc.copies 1)).measure_preimage hB.nullMeasurableSet,
      ENNReal.toReal_mul]
  have h₂ (q : ℝ) (hq : 0 < q) : Q.real (E q) =
      P.toMeasure.real (A ∩ moveField (q^2) 0 0 ⁻¹' B) := by
    have hh : zoomField 2 q ∘ L = moveField (q^2) 0 0 ∘ (zoomField 1 q ∘ L) := by
      funext ω
      simpa [Function.comp_apply,one_add_one_eq_two] using (zoom_shift (L ω) 1 hq).symm
    unfold E
    rw [hh]
    exact ((zoom_preserving hp 1 q).comp hc.center).measureReal_preimage
      (hA.inter ((moveField _ _ _).measurable hB)).nullMeasurableSet
  have ht := (coupled_event_limit hE hF he).add_const (P.toMeasure.real A * P.toMeasure.real B)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h₁,sub_add_cancel,h₂ q hq]

end
end StationaryHorizon
