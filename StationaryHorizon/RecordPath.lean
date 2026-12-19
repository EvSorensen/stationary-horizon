import StationaryHorizon.DriftDriver

open MeasureTheory Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def recordValue (w : WienerPath) (t : ℝ≥0) := sSup (w '' Iic t)

theorem recordValue_le (w : WienerPath) (t : ℝ≥0) (a : ℝ) :
    recordValue w t ≤ a ↔ ∀ s ≤ t, w s ≤ a := by
  have hc : IsCompact (Iic t) := by rw [← Icc_bot]; exact isCompact_Icc
  rw [recordValue,csSup_le_iff (hc.bddAbove_image w.continuous.continuousOn) (nonempty_Iic.image w)]
  exact ⟨fun h s hs => h _ ⟨s,hs,rfl⟩,by rintro h _ ⟨s,hs,rfl⟩; exact h s hs⟩

theorem le_recordValue (w : WienerPath) {s t : ℝ≥0} (hs : s ≤ t) : w s ≤ recordValue w t :=
  (recordValue_le w t _).mp le_rfl s hs

theorem recordValue_continuous :
    Continuous (fun p : WienerPath × ℝ≥0 => recordValue p.1 p.2) := by
  have hc : IsCompact (Iic (1:ℝ≥0)) := by rw [← Icc_bot]; exact isCompact_Icc
  have h : Continuous (fun p : WienerPath × ℝ≥0 =>
      sSup ((fun v => p.1 (p.2*v)) '' Iic (1:ℝ≥0))) := by
    apply hc.continuous_sSup (f := fun (p : WienerPath × ℝ≥0) v => p.1 (p.2*v))
    exact continuous_fst.fst.eval (continuous_fst.snd.mul continuous_snd)
  apply h.congr
  rintro ⟨w,t⟩
  change sSup ((fun v => w (t*v)) '' Iic (1:ℝ≥0)) = sSup (w '' Iic t)
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨t*v,mem_Iic.mpr (mul_le_of_le_one_right zero_le hv),rfl⟩
  rintro ⟨s,hs,rfl⟩
  change s ≤ t at hs
  by_cases ht : t = 0
  · subst t
    exact ⟨0,mem_Iic.mpr zero_le,by simp [le_antisymm hs zero_le]⟩
  exact ⟨s/t,mem_Iic.mpr ((div_le_one (pos_of_ne_zero ht)).mpr hs),congrArg w (mul_div_cancel₀ _ ht)⟩

def recordPath (w : WienerPath) : WienerPath :=
  ⟨recordValue w,recordValue_continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem recordPath_measurable : Measurable recordPath :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (recordValue_continuous.comp (continuous_id.prodMk (continuous_const (y := t)))).measurable

def restartLaw (α : ℝ) := wiener.map (recordPath ∘ driftDriver α)

instance (α : ℝ) : IsProbabilityMeasure (restartLaw α) :=
  (Measure.isProbabilityMeasure_map_iff
    (recordPath_measurable.comp (measurable_driftDriver α)).aemeasurable).mpr inferInstance

end
end StationaryHorizon
