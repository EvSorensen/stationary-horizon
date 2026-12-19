import StationaryHorizon.SpatialCoupling
import StationaryHorizon.JointMixing

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {W : Fin 2 → Ω → LandscapeField}

theorem SpatialCoupling.horizontal (hc : SpatialCoupling P Q L W) (hp : IsDirectedLandscapeLaw P) :
    MixingAlong P.toMeasure (fun x : ℝ => moveField x 0 0) atTop := by
  refine mixing_on_generators (fun x => translate_preserving hp (x,0))
    landscapeCylinders_generate landscapeCylinders_pi landscapeCylinders_univ
    landscapeCylinders_measurable ?_
  intro A ha B hb
  apply ((hc.decorrelate hp ha hb).comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply,Real.sq_sqrt hx]

theorem horizontal_swap (hp : IsDirectedLandscapeLaw P) (x : ℝ)
    {A B : Set LandscapeField} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    P.toMeasure.real (A ∩ moveField (-x) 0 0 ⁻¹' B) =
      P.toMeasure.real (B ∩ moveField x 0 0 ⁻¹' A) := by
  have he : moveField (-x) 0 0 ∘ moveField x 0 0 = id := by
    funext g
    simpa [moveField] using move_inverse x 0 0 g
  have ht : MeasurePreserving (moveField x 0 0) P.toMeasure P.toMeasure :=
    translate_preserving hp (x,0)
  rw [← ht.measureReal_preimage (ha.inter ((moveField (-x) 0 0).measurable hb)).nullMeasurableSet,
    preimage_inter,← preimage_comp,he,preimage_id,inter_comm]

/-- Lemma B.4 from the two-window case of Lemma B.3. -/
theorem SpatialCoupling.mixing (hc : SpatialCoupling P Q L W) (hp : IsDirectedLandscapeLaw P)
    {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) :
    MixingAlong P.toMeasure (fun z : ℝ => moveField (a*z) (b*z) 0) atTop := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul]
    rcases lt_or_gt_of_ne (hne.resolve_right (not_not.mpr rfl)) with hneg | hpos
    · intro A B hA hB
      have hlim : Tendsto (fun z : ℝ => -a*z) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
      rw [mul_comm (P.toMeasure.real A)]
      apply ((hc.horizontal hp B A hB hA).comp hlim).congr
      intro z
      simpa only [Function.comp_apply,neg_mul,neg_neg] using
        (horizontal_swap hp (-a*z) hA hB).symm
    · intro A B hA hB
      exact (hc.horizontal hp A B hA hB).comp (tendsto_id.const_mul_atTop hpos)
  · apply landscape_time_mixing hp (r := fun z : ℝ => (a*z,b*z))
    apply (tendsto_id.const_mul_atTop (abs_pos.mpr hb)).congr'
    filter_upwards [eventually_ge_atTop 0] with z hz
    simp only [abs_mul,abs_of_nonneg hz,id_eq]

end
end StationaryHorizon
