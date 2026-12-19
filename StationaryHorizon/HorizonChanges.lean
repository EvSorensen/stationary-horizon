import StationaryHorizon.HorizonGap
import StationaryHorizon.JumpRate
import StationaryHorizon.GridExpectation

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

def directionIncrement (G : Ω → ℝ → PinnedPath) (x y : ℝ) (ω : Ω) (t : ℝ) :=
  G ω t y - G ω t x

theorem measurable_directionIncrement (hm : ∀ t, Measurable (fun ω => G ω t)) (x y t : ℝ) :
    Measurable (fun ω => directionIncrement G x y ω t) :=
  ((ContinuousMap.measurable_eval y).comp (measurable_subtype_coe.comp (hm t))).sub
    ((ContinuousMap.measurable_eval x).comp (measurable_subtype_coe.comp (hm t)))

omit [MeasurableSpace Ω] in
theorem right_directionIncrement (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (x y : ℝ) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (directionIncrement G x y ω) (Ici t) t := by
  have hh := (hd ω).isRightContinuous t
  apply continuousWithinAt_Ioi_iff_Ici.mp
  exact ((continuous_eval_const y).continuousAt.comp_continuousWithinAt hh).sub
    ((continuous_eval_const x).continuousAt.comp_continuousWithinAt hh)

variable (h : HorizonLaws P G) (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) {x y : ℝ} (hxy : x < y)

include h hm hd hxy

theorem HorizonLaws.increment_cdf {s t z : ℝ} (hst : s < t) (hz : 0 ≤ z) :
    P.real {ω | directionIncrement G x y ω t - directionIncrement G x y ω s ≤ z} =
      incrementFormula (2*(y-x)) (t-s) z := by
  have hx : 0 < (y-x)/2 := by linarith
  have hξ := sub_pos.mpr hst
  have hg := h.gap_cdf hm hd hx hξ hz s
  rw [measureReal_def, h.window_shift hm hd hx hξ, correctedIncrementCDF_eq,
    show 4*((y-x)/2) = 2*(y-x) by ring, show 2*((y-x)/2) = y-x by ring, show s+(t-s) = t by ring] at hg
  obtain ⟨Y, _, hl, hy⟩ := h.spatial_stationarity hm hd x
  have he (v : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val v (y-x)) :=
    (ContinuousMap.measurable_eval _).comp (measurable_eval v)
  have hr := (hl.comp ((he t).sub (he s))).measure_mem_eq (measurableSet_Iic (a := z))
  change P {ω | (Y ω).val t (y-x) - (Y ω).val s (y-x) ≤ z} =
    P {ω | G ω t (y-x) - G ω s (y-x) ≤ z} at hr
  simp only [hy, sub_add_cancel] at hr
  rw [measureReal_def, ← hg, ← hr]
  rfl

theorem HorizonLaws.increment_change (s t : ℝ) (hst : s < t) :
    P {ω | directionIncrement G x y ω s ≠ directionIncrement G x y ω t} =
      ENNReal.ofReal (1 - incrementFormula (2*(y-x)) (t-s) 0) := by
  have he : P.real {ω | directionIncrement G x y ω s = directionIncrement G x y ω t} =
      incrementFormula (2*(y-x)) (t-s) 0 := by
    rw [← h.increment_cdf hm hd hxy hst le_rfl, measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [h.pair_order hst] with ω ho
    apply propext
    simp only [directionIncrement, sub_nonpos]
    exact ⟨fun h => h.ge, fun h => le_antisymm (ho x y hxy.le) h⟩
  have hs := measurableSet_eq_fun (measurable_directionIncrement hm x y s)
    (measurable_directionIncrement hm x y t)
  rw [← he, ← probReal_compl_eq_one_sub hs, ofReal_measureReal]
  rfl

theorem HorizonLaws.expected_changes {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, totalChanges (directionIncrement G x y ω) a b ∂P) =
      ENNReal.ofReal ((b-a)*(2 * √(2*(y-x)/π))) :=
  expected_totalChanges (measurable_directionIncrement hm x y)
    ((h.order hd).mono fun _ ho => fun _ _ hst => ho _ _ hst x y hxy.le)
    (h.increment_change hm hd hxy) (zeroGap_rate (mul_pos two_pos (sub_pos.mpr hxy))) hab

theorem HorizonLaws.finite_increments {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, (directionIncrement G x y ω '' Icc a b).Finite :=
  finite_range_of_change_rate (measurable_directionIncrement hm x y)
    ((h.order hd).mono fun _ ho => fun _ _ hst => ho _ _ hst x y hxy.le)
    (right_directionIncrement hd x y) (h.increment_change hm hd hxy)
    (zeroGap_rate (mul_pos two_pos (sub_pos.mpr hxy))) hab

end
end StationaryHorizon
