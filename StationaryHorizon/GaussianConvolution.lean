import StationaryHorizon.GaussianPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace StationaryHorizon

variable {t ξ : ℝ}

theorem shiftedNormal_bound (ht : 0 < t) (hξ : 0 < ξ) {z : ℝ} (hz : 0 ≤ z) :
    standardNormalCDF (-(z+ξ*t) / √(2*t)) ≤ exp (-(ξ*z)) := by
  refine (standardNormalCDF_bound
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))).trans ?_
  rw [Real.exp_le_exp, div_pow, neg_sq, Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
  field_simp
  nlinarith [sq_nonneg (z - ξ*t)]

theorem weightedIncrement_limit (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (weightedIncrement t ξ) atTop (𝓝 0) := by
  let A (z : ℝ) := (z-ξ*t) / √(2*t)
  let B (z : ℝ) := -(z+ξ*t) / √(2*t)
  have he : Tendsto (fun z => exp (-(ξ*z))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 ξ hξ
  have he' : Tendsto (fun z => z * exp (-(ξ*z))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ξ hξ
  have ha : Tendsto (fun z => exp (-(ξ*z)) * standardNormalCDF (A z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => mul_nonneg (exp_pos _).le measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right (exp_pos _).le measureReal_le_one)
  have hb : Tendsto (fun z => standardNormalCDF (B z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (.of_forall fun _ => measureReal_nonneg)
      ((eventually_ge_atTop 0).mono fun _ hz => shiftedNormal_bound ht hξ hz)
  have hc : Tendsto (fun z => z * standardNormalCDF (B z)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he' ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with z hz using mul_nonneg hz measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 0] with z hz using
        mul_le_mul_of_nonneg_left (shiftedNormal_bound ht hξ hz) hz
  have hd : Tendsto (fun z => gaussianPDFReal 0 1 (B z)) atTop (𝓝 0) := by
    have he'' := he.mul_const (1 / √(2*π))
    rw [zero_mul] at he''
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he''
      (fun z => gaussianPDFReal_nonneg _ _ _) ?_
    intro z
    dsimp only [B]
    rw [← gaussian_tilt ht]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, one_div]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hl := (ha.add ((hb.add (hc.const_mul ξ)).add (hb.const_mul (ξ^2*t)))).sub
    (hd.const_mul (ξ*√(2*t)))
  simp only [mul_zero, add_zero, sub_zero] at hl
  refine hl.congr' (.of_forall fun z => ?_)
  unfold weightedIncrement A B
  ring

/-- The integral of the reflected Brownian maximum formula against the
exponential waiting time. This verifies the convolution in Theorem 2.4.1
of the dissertation directly for any t = σ²d. -/
theorem incrementFormula_convolution (ht : 0 < t) (hξ : 0 < ξ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ u in Ioi z, ξ * exp (-(ξ*u)) * maximumFormula t ξ u) =
      exp (-(ξ*z)) * incrementFormula t ξ z := by
  let f (u : ℝ) := ξ * exp (-(ξ*u)) * maximumFormula t ξ u
  have hc : Continuous standardNormalCDF :=
    continuous_iff_continuousAt.mpr fun x => (standardNormalCDF_deriv x).continuousAt
  have hfc : Continuous f := by unfold f maximumFormula; fun_prop
  have hi : IntegrableOn f (Ioi z) := by
    have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hξ) z).const_mul ξ
    refine he.mono' hfc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := hz.trans (le_of_lt hu)
    have hh : exp (ξ*u) * standardNormalCDF (-(u+ξ*t) / √(2*t)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (shiftedNormal_bound ht hξ hu') (exp_pos _).le).trans ?_
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hm : |maximumFormula t ξ u| ≤ 1 := by
      unfold maximumFormula
      exact abs_sub_le_iff.mpr ⟨sub_le_self _ (mul_nonneg (exp_pos _).le
        measureReal_nonneg) |>.trans measureReal_le_one,
        (sub_le_self _ measureReal_nonneg).trans hh⟩
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos hξ, abs_of_pos (exp_pos _), neg_mul]
    exact mul_le_of_le_one_right (by positivity) hm
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z)
    (f := weightedIncrement t ξ) (f' := fun x => -f x)
    (fun x _ => weightedIncrement_deriv ht ξ x) hi.neg (weightedIncrement_limit ht hξ)
  rw [integral_neg, zero_sub, neg_inj, weightedIncrement_eq ht] at he
  exact he

end StationaryHorizon
