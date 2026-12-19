import StationaryHorizon.KilledMean
import StationaryHorizon.ExponentialPast

open MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def unitMax (w : WienerPath) := max 0 (sSup (w '' Iic 1))

theorem unitMax_nonneg (w : WienerPath) : 0 ≤ unitMax w := le_max_left _ _

theorem unitMax_le (w : WienerPath) {a : ℝ} (ha : 0 ≤ a) :
    unitMax w ≤ a ↔ ∀ t ≤ 1, w t ≤ a := by
  have hc : IsCompact (Iic (1:ℝ≥0)) := by rw [← Icc_bot]; exact isCompact_Icc
  rw [unitMax,max_le_iff,and_iff_right ha,
    csSup_le_iff (hc.bddAbove_image w.continuous.continuousOn) (nonempty_Iic.image w)]
  exact ⟨fun h t ht => h _ ⟨t,ht,rfl⟩,by rintro h _ ⟨t,ht,rfl⟩; exact h t ht⟩

theorem measurable_unitMax : Measurable unitMax := by
  apply measurable_of_Iic
  intro a
  by_cases ha : 0 ≤ a
  · have he : unitMax ⁻¹' Iic a = {w : WienerPath | ∀ t ≤ 1, w t ≤ a} :=
      Set.ext fun w => unitMax_le w ha
    rw [he]
    simp only [ofPred_forall]
    exact (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const t) continuous_const).measurableSet
  · have he : unitMax ⁻¹' Iic a = ∅ :=
      eq_empty_of_forall_notMem fun w h => ha ((unitMax_nonneg w).trans h)
    rw [he]
    exact MeasurableSet.empty

theorem unitMax_law :
    IdentDistrib unitMax (fun w : WienerPath => |w 1|) wiener wiener := by
  have hm := measurable_unitMax
  have hn : Measurable (fun w : WienerPath => |w 1|) := (show Measurable (fun w : WienerPath => w 1) from ContinuousMap.measurable_eval _).norm
  have h₁ : IsProbabilityMeasure (wiener.map unitMax) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h₂ : IsProbabilityMeasure (wiener.map (fun w : WienerPath => |w 1|)) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr inferInstance
  refine ⟨hm.aemeasurable,hn.aemeasurable,Measure.eq_of_cdf _ _ ?_⟩
  ext a
  rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,Measure.map_apply hm measurableSet_Iic,
    Measure.map_apply hn measurableSet_Iic]
  by_cases ha : 0 ≤ a
  · have hp : (0:ℝ) < ((1:ℝ≥0):ℝ) := by simp
    have he := weakMaximumFormula 1 hp 0 ha
    simp only [zero_mul,sub_zero,add_zero,mul_zero,exp_zero,one_mul] at he
    have hw := DL.standardWienerPathLaw_isBrownian.hasLaw_eval 1
    have e₁ : wiener.real {w : WienerPath | w 1 ≤ a} =
        standardNormalCDF (a/√((1:ℝ≥0):ℝ)) := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [← centeredGaussian_lt hp hw a,measureReal_def,measureReal_def]
      change (wiener ((fun w : WienerPath => w 1) ⁻¹' Iic a)).toReal = _
      have hm' : wiener.map (fun w : WienerPath => w 1) = gaussianReal 0 1 := hw.map_eq
      rw [← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Iic,hm',
        measure_congr Iio_ae_eq_Iic.symm]
      exact congrArg ENNReal.toReal (hw.measure_eq (p := fun y => y < a) measurableSet_Iio).symm
    have e₂ : wiener.real {w : WienerPath | w 1 < -a} =
        standardNormalCDF (-a/√((1:ℝ≥0):ℝ)) := centeredGaussian_lt hp hw _
    have sub : {w : WienerPath | w 1 < -a} ⊆ {w | w 1 ≤ a} :=
      fun _ h => (le_of_lt h).trans (neg_le_self ha)
    have hl : unitMax ⁻¹' Iic a = {w : WienerPath | ∀ t ≤ 1, w t ≤ a} :=
      Set.ext fun w => unitMax_le w ha
    have hr : (fun w : WienerPath => |w 1|) ⁻¹' Iic a =
        {w | w 1 ≤ a} \ {w | w 1 < -a} := by
      ext w
      simp only [mem_preimage,mem_Iic,abs_le,mem_sdiff,mem_ofPred_eq,not_lt,and_comm]
    rw [hl,hr]
    exact he.trans ((measureReal_sdiff sub ((ContinuousMap.measurable_eval 1) measurableSet_Iio)).trans
      (congrArg₂ (· - ·) e₁ e₂)).symm
  · have hl : unitMax ⁻¹' Iic a = ∅ :=
      eq_empty_of_forall_notMem fun w h => ha ((unitMax_nonneg w).trans h)
    have hr : (fun w : WienerPath => |w 1|) ⁻¹' Iic a = ∅ :=
      eq_empty_of_forall_notMem fun w h => ha ((abs_nonneg _).trans h)
    rw [hl,hr]

theorem unitMax_square : MemLp unitMax 2 wiener :=
  unitMax_law.memLp_iff.mpr
    ((DL.standardWienerPathLaw_isBrownian.hasLaw_eval 1).memLp IsGaussian.memLp_two_id).norm

end
end StationaryHorizon
