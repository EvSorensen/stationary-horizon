import StationaryHorizon.PassageMark

open MeasureTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

theorem recordPath_mono (w : WienerPath) : Monotone (recordPath w) := by
  intro s t hst
  exact (recordValue_le w s _).mpr fun u hu => le_recordValue w (hu.trans hst)

theorem restartLaw_positive_at (α : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂restartLaw α, 0 < p t := by
  have h := weakMaximumFormula t ht (α/2) (le_refl 0)
  simp only [zero_sub,zero_add,mul_zero,Real.exp_zero,one_mul,sub_self] at h
  have hn := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  refine (ae_map_iff (recordPath_measurable.comp (measurable_driftDriver α)).aemeasurable
    ((ContinuousMap.measurable_eval t) measurableSet_Ioi)).mpr ?_
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro w hw u hu
  have hl : recordValue (driftDriver α w) t ≤ 0 := le_of_not_gt hw
  have he : 2*w u + α*(u:ℝ) ≤ 0 := (recordValue_le _ _ _).mp hl u hu
  linarith only [he]

theorem restartLaw_positive (α : ℝ) :
    ∀ᵐ p ∂restartLaw α, ∀ t > (0:ℝ≥0), 0 < p t := by
  have hcl : IsClosed {w : WienerPath | Monotone w} := by
    have he : {w : WienerPath | Monotone w} =
        ⋂ s : ℝ≥0, ⋂ t : ℝ≥0, ⋂ (_ : s ≤ t), {w | w s ≤ w t} := by
      ext w
      simp only [mem_iInter,mem_ofPred_eq]
      exact ⟨fun h s t => @h s t,fun h _ _ => h _ _⟩
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const _) (continuous_eval_const _)
  have hm : ∀ᵐ p : WienerPath ∂restartLaw α, Monotone p :=
    (ae_map_iff (recordPath_measurable.comp (measurable_driftDriver α)).aemeasurable
      hcl.measurableSet).mpr (.of_forall fun _ => recordPath_mono _)
  filter_upwards [hm,ae_all_iff.mpr fun n : ℕ =>
    restartLaw_positive_at α (show 0 < 1 / ((n:ℝ≥0)+1) by positivity)] with p hp h
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < (t:ℝ) from ht)
  exact (h n).trans_le (hp (NNReal.coe_le_coe.mp (by simpa using hn.le)))

end StationaryHorizon
