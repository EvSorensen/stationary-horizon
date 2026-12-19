import StationaryHorizon.FourPaths
import StationaryHorizon.UnitMaximum
import StationaryHorizon.WienerRotation

open MeasureTheory
open scoped NNReal

namespace StationaryHorizon

noncomputable section

theorem wiener_neg_law : MeasurePreserving (fun w : WienerPath => -w) wiener wiener := by
  have hm : Measurable (fun w : WienerPath => -w) := measurable_id.neg
  have hp : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
  refine ⟨hm,?_⟩
  calc
    _ = (doubleWiener.map Prod.fst).map (fun w : WienerPath => -w) := by rw [hp.map_eq]
    _ = doubleWiener.map (wienerLine (-1) 0) := by
      rw [Measure.map_map hm hp.measurable]
      congr 1
      funext p
      simp [wienerLine]
    _ = wiener := (wienerLine_law (by norm_num : (-1:ℝ)^2 + 0^2 = 1)).map_eq

def unitSize (w : WienerPath) := unitMax w + unitMax (-w)

theorem unitSize_nonneg (w : WienerPath) : 0 ≤ unitSize w :=
  add_nonneg (unitMax_nonneg _) (unitMax_nonneg _)

theorem unitSize_abs (w : WienerPath) {t : ℝ≥0} (ht : t ≤ 1) :
    |w t| ≤ unitSize w := by
  have h (p : WienerPath) := (unitMax_le p (unitMax_nonneg p)).mp le_rfl t ht
  apply abs_le'.mpr
  exact ⟨(h w).trans (le_add_of_nonneg_right (unitMax_nonneg _)),
    (h (-w)).trans (le_add_of_nonneg_left (unitMax_nonneg _))⟩

def cellRadius (p : Quad WienerPath) :=
  1 + 4 * ((unitSize p.1.1 + unitSize p.1.2) + (unitSize p.2.1 + unitSize p.2.2))

theorem cellRadius_pos (p : Quad WienerPath) : 0 < cellRadius p :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (unitSize_nonneg _) (unitSize_nonneg _))
      (add_nonneg (unitSize_nonneg _) (unitSize_nonneg _))))

theorem cellRadius_measurable : Measurable cellRadius := by
  have hm : Measurable unitSize :=
    measurable_unitMax.add (measurable_unitMax.comp wiener_neg_law.measurable)
  unfold cellRadius
  fun_prop

set_option maxHeartbeats 600000 in
theorem cellRadius_square : MemLp cellRadius 2 (quadLaw wiener) := by
  have hm : MemLp unitSize 2 wiener := unitMax_square.add
    (unitMax_square.comp_measurePreserving wiener_neg_law)
  have hp : MemLp (fun p : WienerPair => unitSize p.1 + unitSize p.2) 2 doubleWiener :=
    (hm.comp_measurePreserving (measurePreserving_fst (ν := wiener))).add
      (hm.comp_measurePreserving (measurePreserving_snd (μ := wiener)))
  have hl : MemLp (fun p : Quad WienerPath => unitSize p.1.1 + unitSize p.1.2)
      2 (quadLaw wiener) := hp.comp_measurePreserving measurePreserving_fst
  have hr : MemLp (fun p : Quad WienerPath => unitSize p.2.1 + unitSize p.2.2)
      2 (quadLaw wiener) := hp.comp_measurePreserving measurePreserving_snd
  exact (memLp_const (μ := quadLaw wiener) (1:ℝ)).add ((hl.add hr).const_smul (4:ℝ))

end
end StationaryHorizon
