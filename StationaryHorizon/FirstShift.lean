import StationaryHorizon.PassageMeasurable

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def finiteHit (α a : ℝ) (B : Set ℝ≥0) :=
  {w | Reaches (driftDriver α w) a ∧ barrierTime (driftDriver α w) a ∈ B}

theorem finiteHit_measurable (α a : ℝ) {B : Set ℝ≥0} (hb : MeasurableSet B) :
    MeasurableSet (finiteHit α a B) :=
  (measurable_reaches.preimage ((measurable_driftDriver α).prodMk measurable_const)).inter
    (hb.preimage (passage_measurable α a))

theorem capHit_iff (α a : ℝ) (T : ℝ≥0) (w : WienerPath) :
    capHit α a (T+1) w ≤ T ↔ w ∈ finiteHit α a (Iic T) := by
  constructor
  · intro h
    have hx := (hittingBtwn_le_iff_of_isClosed_provider (driveAt α) (Ici a)
      (T+1) T w isClosed_Ici (driftDriver α w).continuous (lt_add_one _)).mp h
    obtain ⟨u,hu,he⟩ := hx
    exact ⟨⟨u,he⟩,(passage_le (w := driftDriver α w) he).trans hu⟩
  rintro ⟨hh,ht⟩
  rw [capHit_eq hh ((show barrierTime (driftDriver α w) a ≤ T from ht).trans le_self_add)]
  exact ht

theorem firstShift_bounded (α a : ℝ) (T : ℝ≥0) {B : Set ℝ≥0} (hb : MeasurableSet B)
    {E : Set WienerPath} (he : MeasurableSet E) :
    wiener (finiteHit α a (Iic T ∩ B) ∩ firstShift α a ⁻¹' E) =
      wiener (finiteHit α a (Iic T ∩ B)) * wiener E := by
  let τ := capHit α a (T+1)
  have ht : Measurable τ := by
    have h := capHit_stop α a (T+1)
    simpa only [WithTop.untopD_coe] using (h.measurable.untopD 0).mono h.measurableSpace_le le_rfl
  let F := fun w => (τ w,brownianIncrementPath (τ w) w)
  have hm : Measurable F := ht.prodMk (measurable_path_shift.comp (ht.prodMk measurable_id))
  have hτ (w : WienerPath) (hw : τ w ≤ T) :
      τ w = barrierTime (driftDriver α w) a := by
    have hl := (capHit_iff α a T w).mp hw
    exact capHit_eq hl.1 ((show barrierTime (driftDriver α w) a ≤ T from hl.2).trans le_self_add)
  have hr : finiteHit α a (Iic T ∩ B) = τ ⁻¹' (Iic T ∩ B) := by
    ext w
    change (Reaches (driftDriver α w) a ∧ barrierTime (driftDriver α w) a ≤ T ∧ barrierTime (driftDriver α w) a ∈ B) ↔ τ w ≤ T ∧ τ w ∈ B
    constructor
    · rintro ⟨hh,hw,hb'⟩
      have hl := (capHit_iff α a T w).mpr ⟨hh,hw⟩
      exact ⟨hl,by rw [hτ w hl]; exact hb'⟩
    · rintro ⟨hw,hb'⟩
      have hl := (capHit_iff α a T w).mp hw
      exact ⟨hl.1,hl.2,by rwa [← hτ w hw]⟩
  have hl : τ ⁻¹' (Iic T ∩ B) ∩ firstShift α a ⁻¹' E = F ⁻¹' ((Iic T ∩ B) ×ˢ E) := by
    ext w
    change (τ w ∈ Iic T ∩ B ∧ firstShift α a w ∈ E) ↔
      (τ w ∈ Iic T ∩ B ∧ brownianIncrementPath (τ w) w ∈ E)
    exact and_congr_right fun hw => by rw [hτ w hw.1]; rfl
  have hA : MeasurableSet (Iic T ∩ B) := measurableSet_Iic.inter hb
  have hx : wiener.map F = (wiener.map τ).prod wiener := capHit_independent α a (T+1)
  rw [hr,hl,← Measure.map_apply hm (hA.prod he),hx,Measure.prod_prod,Measure.map_apply ht hA]

end
end StationaryHorizon
