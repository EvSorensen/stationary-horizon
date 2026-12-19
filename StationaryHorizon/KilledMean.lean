import StationaryHorizon.KilledDistance
import StationaryHorizon.GaussianInterval

open MeasureTheory ProbabilityTheory PathLaws Real Set
open scoped NNReal

namespace StationaryHorizon

/-- Reflection cancels the two signed endpoint contributions from paths
which have already hit the barrier. -/
theorem killed_mean (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    (∫ w in survives T a, a - w T ∂wiener) = a := by
  let A := {w : WienerPath | w T < a}
  let B := {w : WienerPath | a < w T}
  let C := brownianChamberPath T 0 ⁻¹' crossedBelow T a
  have mc : MeasurableSet C := (measurable_chamberPath T) (measurable_crossedBelow T a)
  have mb : MeasurableSet B := (ContinuousMap.measurable_eval T) measurableSet_Ioi
  have sub : C ⊆ A := by
    intro w hw
    have hw' : 0 + w T < a := hw.2
    change w T < a
    simpa only [zero_add] using hw'
  have dis : Disjoint A B := disjoint_left.mpr fun w h₁ h₂ =>
    lt_asymm (show w T < a from h₁) (show a < w T from h₂)
  have hi : Integrable (fun w : WienerPath => a - w T) wiener :=
    (integrable_const _).sub (integrable_wiener_end T)
  have hs : ∀ w : WienerPath, w ∉ A ∪ B → a - w T = 0 := by
    intro w hw
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt fun h => hw (.inl h))
      (le_of_not_gt fun h => hw (.inr h)))
  have ht : (∫ w : WienerPath, w T ∂wiener) = (0:ℝ) :=
    (DL.standardWienerPathLaw_isBrownian.hasLaw_eval T).integral_eq.trans integral_id_gaussianReal
  rw [setIntegral_congr_set (survives_ae T ha),setIntegral_sdiff mc hi.integrableOn sub,
    crossed_integral T ha.le,sub_neg_eq_add,
    ← setIntegral_union dis mb hi.integrableOn hi.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    integral_sub (integrable_const _) (integrable_wiener_end T),
    ht]
  simp

theorem survival_bound {T : ℝ≥0} (ht : 0 < (T:ℝ)) {a : ℝ} (ha : 0 < a) :
    wiener.real (survives T a) ≤ 2*a / √(T:ℝ) := by
  have he := strictMaximumFormula T ht 0 ha
  simp only [zero_mul,add_zero,sub_zero,mul_zero,exp_zero,one_mul] at he
  have hw := DL.standardWienerPathLaw_isBrownian.hasLaw_eval T
  rw [← centeredGaussian_lt ht hw a,← centeredGaussian_lt ht hw (-a)] at he
  have sub : {w : WienerPath | w T < -a} ⊆ {w | w T < a} :=
    fun _ h => lt_trans h (neg_lt_self ha)
  rw [← measureReal_sdiff sub ((ContinuousMap.measurable_eval T) measurableSet_Iio)] at he
  apply le_trans (b := (gaussianReal 0 T).real (Icc (0-a) (0+a))) _ (gaussian_short_interval ht 0 ha.le)
  change wiener.real {w : WienerPath | ∀ t ≤ T, w t < a} ≤ _
  have heq : wiener {w : WienerPath | w T ∈ Icc (0-a) (0+a)} =
      gaussianReal 0 T (Icc (0-a) (0+a)) := hw.measure_eq
        (p := fun x => x ∈ Icc (0-a) (0+a)) measurableSet_Icc
  rw [he,measureReal_def,measureReal_def,← heq]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro w hw'
  simp only [zero_sub,zero_add]
  exact ⟨le_of_not_gt (show ¬w T < -a from hw'.2),le_of_lt (show w T < a from hw'.1)⟩

end StationaryHorizon
