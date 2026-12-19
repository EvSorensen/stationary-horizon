import StationaryHorizon.ExponentialTilt
import StationaryHorizon.GridCoordinate

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

abbrev GridPrefix (m : ℕ) := (Finset.range m) → ℝ

abbrev prefixLaw (m : ℕ) (r : ℝ) :=
  Measure.pi (fun _ : (Finset.range m) => expMeasure r)

theorem grid_prefix_law {r : ℝ} (hr : 0 < r) (m : ℕ) :
    MeasurePreserving (fun p : ℕ → ℝ => fun i : Finset.range m => p i.val)
      (iidGrid ℕ (expMeasure r)) (prefixLaw m r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact ⟨Measurable.of_eval fun i => measurable_pi_apply _,
    Measure.infinitePi_map_restrict _ (I := Finset.range m)⟩

theorem prefix_sum_eq (p : ℕ → ℝ) (m : ℕ) :
    ∑ i : Finset.range m, p i.val = ∑ i ∈ Finset.range m, p i :=
  Finset.sum_attach _ _

def prefixTilt {m : ℕ} (r s : ℝ) (x : GridPrefix m) :=
  ∏ i, expTilt r s (x i)

theorem prefix_tilt_measurable (m : ℕ) (r s : ℝ) :
    Measurable (prefixTilt (m := m) r s) := by
  unfold prefixTilt
  apply Finset.measurable_fun_prod
  intro i _
  exact (expTilt_measurable _ _).comp (measurable_pi_apply _)

theorem prefix_tilt_eq {m : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : GridPrefix m) :
    prefixTilt r s x = ENNReal.ofReal ((s/r)^m * exp ((r-s) * ∑ i, x i)) := by
  unfold prefixTilt expTilt
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    Finset.card_range,← Real.exp_sum,← Finset.mul_sum]

theorem prefix_mgf {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (m : ℕ) :
    ∫⁻ x : GridPrefix m, ENNReal.ofReal (exp ((r-s) * ∑ i, x i)) ∂prefixLaw m r =
      ENNReal.ofReal ((r/s)^m) := by
  have := isProbabilityMeasure_expMeasure hs
  have hh : ∫⁻ x, prefixTilt r s x ∂prefixLaw m r = 1 := by
    have he : prefixLaw m s = (prefixLaw m r).withDensity (prefixTilt r s) :=
      exp_tilt_pi hr hs _
    rw [← Measure.restrict_univ (μ := prefixLaw m r),← withDensity_apply _ MeasurableSet.univ,
      ← he,measure_univ]
  have he (x : GridPrefix m) : ENNReal.ofReal (exp ((r-s) * ∑ i, x i)) =
      ENNReal.ofReal ((r/s)^m) * prefixTilt r s x := by
    rw [prefix_tilt_eq hr hs,← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc,← mul_pow,show r/s*(s/r) = 1 by field_simp,one_pow,one_mul]
  simp_rw [he]
  rw [lintegral_const_mul _ (prefix_tilt_measurable m r s),hh,mul_one]

end

end StationaryHorizon
