import StationaryHorizon.BrownianSplit

open MeasureTheory ProbabilityTheory Set Real PathLaws
open scoped NNReal ENNReal

namespace StationaryHorizon

theorem gaussian_short_interval {T : ℝ≥0} (ht : 0 < (T:ℝ)) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 T).real (Icc (c-r) (c+r)) ≤ 2*r / √(T:ℝ) := by
  have hv : T ≠ 0 := ne_of_gt ht
  have hb (x : ℝ) : gaussianPDFReal 0 T x ≤ 1 / √(T:ℝ) := by
    rw [gaussianPDFReal_def]
    have he : Real.exp (-(x-0)^2 / (2*(T:ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    apply (mul_le_of_le_one_right (by positivity) he).trans
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact sqrt_le_sqrt (le_mul_of_one_le_left ht.le (by linarith [Real.two_le_pi]))
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : IntegrableOn (fun _ : ℝ => 1 / √(T:ℝ)) (Icc (c-r) (c+r)) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  refine (integral_mono (integrable_gaussianPDFReal _ _).integrableOn hi hb).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : c-r ≤ c+r),smul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)}

theorem brownian_short_interval (h : IsTwoSidedBrownianReal B P) (x c : ℝ)
    {u : ℝ} (hu : 0 < u) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | |B ω (x+u) - B ω x - c| ≤ r} ≤ 2*r / √u := by
  let T : ℝ≥0 := ⟨u,hu.le⟩
  have hl := (h.independent_increment_half_paths x).1.hasLaw_eval T
  have he : {ω | |B ω (x+u) - B ω x - c| ≤ r} =
      {ω | forwardIncrementHalfPath x (B ω) T ∈ Icc (c-r) (c+r)} := by
    ext ω
    change |B ω (x+u) - B ω x - c| ≤ r ↔ forwardIncrementHalfPath x (B ω) T ∈ Icc (c-r) (c+r)
    rw [forwardIncrementHalfPath_apply,mem_Icc,abs_le]
    change (-r ≤ B ω (x+u) - B ω x - c ∧ B ω (x+u) - B ω x - c ≤ r) ↔
      (c-r ≤ B ω (x+u) - B ω x ∧ B ω (x+u) - B ω x ≤ c+r)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he,measureReal_def,hl.measure_eq (p := fun z => z ∈ Icc (c-r) (c+r)) measurableSet_Icc]
  exact gaussian_short_interval (T := T) hu c hr

end StationaryHorizon
