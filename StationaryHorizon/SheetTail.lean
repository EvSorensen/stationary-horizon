module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A uniform one-point upper tail suffices along integer starting points.
The threshold (m/a)^(2/3) gives a summable bound C exp(-m). -/
theorem sublinear_of_tail {Y : ℕ → Ω → ℝ} {C a : ℝ} (ha : 0 < a)
    (ht : ∀ (m : ℕ) (u : ℝ), 0 < u →
      P.real {ω | u < |Y m ω|} ≤ C * Real.exp (-a * u ^ ((3 : ℝ) / 2))) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => Y m ω / m) atTop (𝓝 0) := by
  let b (m : ℕ) := ((m : ℝ)/a) ^ ((2 : ℝ)/3)
  let bad (m : ℕ) := {ω | 0 < m ∧ b m < |Y m ω|}
  have hs : (∑' m, P (bad m)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_)
      (lt_top_iff_ne_top.mpr (Real.summable_exp_neg_nat.mul_left C).tsum_ofReal_ne_top))
    intro m
    by_cases hm : 0 < m
    · have hb := ht m (b m) (by unfold b; positivity)
      have he : -a * (b m)^((3 : ℝ)/2) = -(m : ℝ) := by
        unfold b
        rw [← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)/a)]
        norm_num
        field_simp
      rw [he] at hb
      simp only [bad, hm, true_and]
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal hb)
    · simp [bad, hm]
  have hlim : Tendsto (fun m : ℕ => b m / m) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).div_const (a ^ ((2 : ℝ)/3))
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold b
    simp only [Function.comp_apply, Real.div_rpow (Nat.cast_nonneg m) ha.le]
    rw [show -(1/3 : ℝ) = 2/3 - 1 by norm_num, Real.rpow_sub_one (by positivity : (m : ℝ) ≠ 0)]
    ring
  filter_upwards [ae_eventually_notMem hs] with ω hω
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun m : ℕ => -(b m / m))
    atTop (𝓝 0) by simpa using hlim.neg) hlim
  · filter_upwards [hω, eventually_gt_atTop 0] with m h hm
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (not_lt.mp fun h' => h ⟨hm, h'⟩)).1
      (Nat.cast_nonneg m)
  · filter_upwards [hω, eventually_gt_atTop 0] with m h hm
    exact div_le_div_of_nonneg_right (abs_le.mp (not_lt.mp fun h' => h ⟨hm, h'⟩)).2
      (Nat.cast_nonneg m)

theorem sheet_sublinear {L : Ω → C(ℝ × ℝ, ℝ)} {C a : ℝ} (ha : 0 < a)
    (ht : ∀ x y u : ℝ, 0 < u →
      P.real {ω | u < |L ω (x,y) + (x-y)^2|} ≤ C * Real.exp (-a * u ^ ((3 : ℝ) / 2)))
    (q y : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (L ω (q*m,y) + (y-q*m)^2) / m) atTop (𝓝 0) := by
  refine sublinear_of_tail (C := C) (Y := fun m ω => L ω (q*m,y) + (y-q*m)^2) ha ?_
  intro m u hu
  simpa only [show (y-q*(m:ℝ))^2 = (q*m-y)^2 by ring] using ht (q*m) y u hu

end StationaryHorizon
