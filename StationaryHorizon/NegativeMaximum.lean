import StationaryHorizon.Endpoints
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Exponential

open Filter MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)

theorem standardNormalCDF_atTop :
    Tendsto standardNormalCDF atTop (𝓝 1) := by
  have he : standardNormalCDF = fun u => cdf (gaussianReal 0 1) u :=
    funext fun u => (cdf_eq_real _ u).symm
  rw [he]
  exact tendsto_cdf_atTop _

theorem wiener_negative_drift {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 ≤ z) :
    wiener.real {w | ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ z} = 1 - exp (-(ξ*z)) := by
  let T (n : ℕ) := ((n:ℝ≥0)+1)^2
  let A (n : ℕ) := {w : Paths | ∀ u ≤ T n, w u + -ξ/2*(u:ℝ) ≤ z}
  have hm (n : ℕ) : MeasurableSet (A n) := by
    unfold A
    simp only [ofPred_forall]
    have h (u : ℝ≥0) : IsClosed {w : Paths | w u + -ξ/2*(u:ℝ) ≤ z} :=
      isClosed_le ((continuous_eval_const u).add continuous_const) continuous_const
    exact (isClosed_iInter fun u => isClosed_iInter fun _ => h u).measurableSet
  have ha : Antitone A := by
    intro i j hij w hw u hu
    exact hw u (hu.trans (by unfold T; gcongr))
  have he : (⋂ n, A n) = {w : Paths | ∀ u : ℝ≥0, w u + -ξ/2*(u:ℝ) ≤ z} := by
    ext w
    rw [mem_iInter]
    constructor
    · intro h u
      obtain ⟨n, hn⟩ := exists_nat_gt (u:ℝ)
      apply h n u
      change (u:ℝ) ≤ ((T n):ℝ)
      simp only [T, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      nlinarith [sq_nonneg (n:ℝ), show (0:ℝ) ≤ n by positivity]
    · exact fun h n u _ => h u
  have hp := tendsto_measure_iInter_atTop (μ := wiener)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [he] at hp
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hv := tendsto_const_nhds.div_atTop (a := z) hn
  have hu := hn.const_mul_atTop (show 0 < ξ/2 by positivity)
  have h₁ := standardNormalCDF_atTop.comp (hv.add_atTop hu)
  have h₂ := standardNormalCDF_atTop.comp (hv.neg.add_atTop hu)
  have hl := h₁.sub (h₂.const_mul (exp (-(ξ*z))))
  rw [mul_one] at hl
  refine tendsto_nhds_unique hr (hl.congr' ?_)
  filter_upwards with n
  change _ = wiener.real (A n)
  unfold A
  have hT : (T n : ℝ) = ((n:ℝ)+1)^2 := by simp [T]
  rw [weakMaximumFormula (T n) (by rw [hT]; positivity) _ hz, hT,
    Real.sqrt_sq (by positivity)]
  simp only [Function.comp_apply]
  have hk : (n:ℝ)+1 ≠ 0 := by positivity
  congr 2 <;> (congr 1; field_simp <;> ring)

end
end StationaryHorizon
