import StationaryHorizon.DriftDriver
import PathLaws.Markov.ClosedSetHit
import PathLaws.Markov.Provider.StrongMarkov

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def driveAt (α : ℝ) (t : ℝ≥0) (w : WienerPath) := driftDriver α w t

def capHit (α a : ℝ) (T : ℝ≥0) : WienerPath → ℝ≥0 :=
  hittingBtwn (driveAt α) (Ici a) 0 T

theorem drive_adapted (α : ℝ) : Adapted brownianNaturalFiltration (driveAt α) := by
  intro t
  have hm : Measurable[brownianNaturalFiltration t] (fun w : WienerPath => w t) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (fun w : WienerPath => w t) _ ≤
      ⨆ j ≤ t, MeasurableSpace.comap (fun w : WienerPath => w j) _
    exact le_iSup₂_of_le t le_rfl le_rfl
  exact (measurable_const.mul hm).add measurable_const

theorem capHit_stop (α a : ℝ) (T : ℝ≥0) :
    IsStoppingTime brownianNaturalFiltration (fun w => (capHit α a T w : WithTop ℝ≥0)) :=
  isStoppingTime_hittingBtwn_of_continuous_provider _ _ _ _ isClosed_Ici
    (fun w => (driftDriver α w).continuous) (drive_adapted α)

/-- The path increment law at the capped first passage factorizes
from the whole capped time, for every drift and barrier. -/
theorem capHit_independent (α a : ℝ) (T : ℝ≥0) :
    wiener.map (fun w => (capHit α a T w,brownianIncrementPath (capHit α a T w) w)) =
      (wiener.map (capHit α a T)).prod wiener := by
  have hτ := capHit_stop α a T
  have ht : Measurable[hτ.measurableSpace] (capHit α a T) := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hm : Measurable (capHit α a T) := ht.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hd,hi⟩ := brownian_strong_markov_provider _ DL.standardWienerPathLaw_isBrownian _ hτ
  have hx : IndepFun (capHit α a T) (fun w => brownianIncrementPath (capHit α a T w) w)
      wiener := (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hi ht.comap_le)
  exact (hx.map_prod_eq_prod_map_map hm.aemeasurable hd.aemeasurable).trans
    (congrArg (Measure.prod (wiener.map (capHit α a T))) hd.map_eq)

end
end StationaryHorizon
