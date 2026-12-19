import StationaryHorizon.Reflection
import StationaryHorizon.GaussianPrimitive

open Filter MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)
local notation "Seg[" T "]" => C(Icc (0 : ℝ) (T : ℝ), ℝ)

theorem centeredGaussian_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {T : ℝ≥0} (hT : 0 < (T:ℝ))
    (hX : HasLaw X (gaussianReal 0 T) P) (u : ℝ) :
    P.real {ω | X ω < u} = standardNormalCDF (u / √(T:ℝ)) := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hs : 0 < √(T:ℝ) := sqrt_pos.mpr hT
  have he : (gaussianReal 0 1).map (√(T:ℝ) * ·) = gaussianReal 0 T := by
    have hv : NNReal.mk (√(T:ℝ)^2) (sq_nonneg _) = T := NNReal.eq (sq_sqrt hT.le)
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hv]
  have hmul : Measurable (fun x : ℝ => √(T:ℝ)*x) := measurable_const.mul measurable_id
  rw [measureReal_def, hX.measure_eq (p := fun x => x < u) measurableSet_Iio, ← he]
  change ((Measure.map (fun x => √(T:ℝ)*x) (gaussianReal 0 1)) (Iio u)).toReal = _
  rw [Measure.map_apply hmul measurableSet_Iio]
  have hp : (√(T:ℝ) * ·) ⁻¹' (Iio u) = Iio (u / √(T:ℝ)) := by
    ext x
    simp only [mem_preimage, mem_Iio, lt_div_iff₀ hs, mul_comm]
  rw [hp, measure_congr Iio_ae_eq_Iic]
  rfl

theorem strictMaximumFormula (T : ℝ≥0) (hT : 0 < (T:ℝ)) (a : ℝ)
    {z : ℝ} (hz : 0 < z) :
    wiener.real {w | ∀ u ≤ T, w u + a*(u:ℝ) < z} =
      standardNormalCDF ((z-a*(T:ℝ))/√(T:ℝ)) - exp (2*a*z) *
        standardNormalCDF ((-(z+a*(T:ℝ)))/√(T:ℝ)) := by
  let F := fun w : Paths => addSlope T a (brownianChamberPath T 0 w)
  have hm : Measurable F :=
    (show Measurable (addSlope T a) by unfold addSlope; fun_prop).comp (measurable_chamberPath T)
  let A := {w : Paths | w T < z - a*(T:ℝ)}
  let B := F ⁻¹' crossedBelow T z
  have hBA : B ⊆ A := by
    intro w hw
    have hx : 0 + w T + a*(T:ℝ) < z := hw.2
    exact lt_sub_iff_add_lt.mpr (by simpa using hx)
  have he : {w : Paths | ∀ u ≤ T, w u + a*(u:ℝ) < z} =ᵐ[wiener] A \ B := by
    filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
    apply propext
    constructor
    · intro h
      refine ⟨lt_sub_iff_add_lt.mpr (h T le_rfl), ?_⟩
      rintro ⟨⟨u,hu⟩,_⟩
      have he' : 0 + w ⟨u.1,u.2.1⟩ + a*u.1 = z := hu
      rw [zero_add] at he'
      exact (h ⟨u.1,u.2.1⟩ u.2.2).ne he'
    · rintro ⟨ha,hb⟩ u hu
      by_contra! h
      have hc : Continuous (fun s : ℝ≥0 => w s + a*(s:ℝ)) :=
        w.continuous.add (continuous_const.mul NNReal.continuous_coe)
      have h0 : w 0 + a*((0:ℝ≥0):ℝ) ≤ z := by simpa [hw] using hz.le
      obtain ⟨s,hs,he'⟩ := intermediate_value_Icc (show 0 ≤ u from zero_le)
        hc.continuousOn ⟨h0,h⟩
      apply hb
      refine ⟨⟨⟨s, s.2, hs.2.trans hu⟩, ?_⟩, ?_⟩
      · change 0 + w s + a*(s:ℝ) = z
        rw [zero_add]
        exact he'
      · change 0 + w T + a*(T:ℝ) < z
        rw [zero_add]
        exact lt_sub_iff_add_lt.mp ha
  have he₁ : wiener.real A = standardNormalCDF ((z-a*(T:ℝ))/√(T:ℝ)) :=
    centeredGaussian_lt hT (DL.standardWienerPathLaw_isBrownian.hasLaw_eval T) _
  have hn := gaussianReal_neg (DL.standardWienerPathLaw_isBrownian.hasLaw_eval T)
  rw [neg_zero] at hn
  have he₂ := centeredGaussian_lt hT hn (-(z+a*(T:ℝ)))
  have hr : wiener.real B = exp (2*a*z) * standardNormalCDF (-(z+a*(T:ℝ))/√(T:ℝ)) := by
    have ht : {w : Paths | z < w T - a*(T:ℝ)} = {w | -w T < -(z+a*(T:ℝ))} := by
      ext w
      simp only [mem_ofPred_eq, neg_lt_neg_iff, lt_sub_iff_add_lt]
    change (wiener {w | addSlope T a (brownianChamberPath T 0 w) ∈ crossedBelow T z}).toReal = _
    rw [
      drift_reflection T hT a hz.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
      ht, ← he₂]
    rfl
  rw [measureReal_congr he, measureReal_sdiff hBA (hm (measurable_crossedBelow T z)), he₁, hr]

/-- Distribution formula at every nonnegative barrier, including zero. -/
theorem weakMaximumFormula (T : ℝ≥0) (hT : 0 < (T:ℝ)) (a : ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    wiener.real {w | ∀ u ≤ T, w u + a*(u:ℝ) ≤ z} =
      standardNormalCDF ((z-a*(T:ℝ))/√(T:ℝ)) - exp (2*a*z) *
        standardNormalCDF ((-(z+a*(T:ℝ)))/√(T:ℝ)) := by
  let F := fun b : ℝ => standardNormalCDF ((b-a*(T:ℝ))/√(T:ℝ)) - exp (2*a*b) *
    standardNormalCDF ((-(b+a*(T:ℝ)))/√(T:ℝ))
  have hn : Continuous standardNormalCDF :=
    continuous_iff_continuousAt.mpr fun u => (standardNormalCDF_deriv u).continuousAt
  have hc : Continuous F := by unfold F; fun_prop
  apply le_antisymm
  · refine ge_of_tendsto ((hc.continuousWithinAt (x := z) (s := Ioi z)).tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    change _ ≤ F b
    unfold F
    rw [← strictMaximumFormula T hT a (hz.trans_lt hb)]
    exact measureReal_mono (fun w hw u hu => (hw u hu).trans_lt hb)
  · rcases hz.eq_or_lt with rfl | hz
    · simp only [zero_sub, zero_add, mul_zero, exp_zero, one_mul, sub_self]
      exact measureReal_nonneg
    rw [← strictMaximumFormula T hT a hz]
    exact measureReal_mono (fun w hw u hu => (hw u hu).le)

/-- Time 2t and drift ξ/2 in the standard Brownian parametrization
give variance 2t and total drift ξt. -/
theorem varianceTwo_maximum {t : ℝ} (ht : 0 < t) (ξ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    wiener.real {w | ∀ u ≤ (2*t).toNNReal, w u + ξ/2*(u:ℝ) ≤ z} = maximumFormula t ξ z := by
  have he : ((2*t).toNNReal : ℝ) = 2*t := Real.coe_toNNReal _ (by positivity)
  rw [weakMaximumFormula _ (by rw [he]; positivity) _ hz, he, maximumFormula,
    show ξ/2*(2*t) = ξ*t by ring, show 2*(ξ/2)*z = ξ*z by ring]

end
end StationaryHorizon
