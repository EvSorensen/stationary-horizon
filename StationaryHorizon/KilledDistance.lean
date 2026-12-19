import StationaryHorizon.Endpoints
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

abbrev WienerPath := C(ℝ≥0,ℝ)

def survives (T : ℝ≥0) (a : ℝ) : Set WienerPath := {w | ∀ t ≤ T, w t < a}

theorem survives_open (T : ℝ≥0) (a : ℝ) : IsOpen (survives T a) :=
  ContinuousMap.isOpen_setOfPred_mapsTo (show IsCompact (Iic T) by
    rw [← Icc_bot]; exact isCompact_Icc) isOpen_Iio

theorem survives_ae (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    survives T a =ᵐ[wiener] {w : WienerPath | w T < a} \
      (brownianChamberPath T 0 ⁻¹' crossedBelow T a) := by
  filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
  apply propext
  constructor
  · intro h
    refine ⟨h T le_rfl,?_⟩
    rintro ⟨⟨u,hu⟩,_⟩
    have he : 0 + w ⟨u.1,u.2.1⟩ = a := hu
    rw [zero_add] at he
    exact (h _ u.2.2).ne he
  · rintro ⟨ht,hn⟩ t hle
    by_contra! h
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show 0 ≤ t from zero_le)
      w.continuous.continuousOn (show a ∈ Icc (w 0) (w t) from ⟨by rw [hw]; exact ha.le,h⟩)
    apply hn
    refine ⟨⟨⟨s,s.2,hs.2.trans hle⟩,?_⟩,?_⟩
    · change 0 + w s = a
      rwa [zero_add]
    · change 0 + w T < a
      rwa [zero_add]

theorem integrable_wiener_end (T : ℝ≥0) : Integrable (fun w : WienerPath => w T) wiener :=
  (DL.standardWienerPathLaw_isBrownian.hasLaw_eval T).integrable IsGaussian.integrable_id

theorem crossed_integral (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    (∫ w in brownianChamberPath T 0 ⁻¹' crossedBelow T a, a - w T ∂wiener) =
      -∫ w in {w : WienerPath | a < w T}, a - w T ∂wiener := by
  have he := congrArg (fun μ : Measure ℝ => ∫ x, a - x ∂μ) (crossedBelow_endpoint T ha)
  have hm : Measurable (fun w : WienerPath => 2*a - w T) :=
    measurable_const.sub (ContinuousMap.measurable_eval T)
  have hf : Measurable (fun x : ℝ => a - x) := measurable_const.sub measurable_id
  rw [integral_map (ContinuousMap.measurable_eval T).aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable] at he
  rw [he,← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  ring

end
end StationaryHorizon
