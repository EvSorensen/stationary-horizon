import StationaryHorizon.KilledDistance
import StationaryHorizon.Halves

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def stopAt (t : ℝ≥0) (w : WienerPath) : WienerPath :=
  ⟨fun u => w (min u t),by fun_prop⟩

theorem stopAt_measurable (t : ℝ≥0) : Measurable (stopAt t) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem shift_wiener (t : ℝ≥0) :
    MeasurePreserving (brownianIncrementPath t) wiener wiener := by
  refine wiener_of_brownian ?_ (DL.standardWienerPathLaw_isBrownian.shift t)
  exact ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval (t+u)).sub (ContinuousMap.measurable_eval t)

private theorem path_meas {Ω : Type*} (m : MeasurableSpace Ω) (f : Ω → WienerPath)
    (h : ∀ s, Measurable[m] fun x => f x s) : Measurable[m] f :=
  ContinuousMap.measurable_iff_eval.mpr h

theorem stop_shift_independent (t : ℝ≥0) :
    IndepFun (stopAt t) (brownianIncrementPath t) wiener := by
  let X := fun w : WienerPath => fun s : Iic t => w s
  let Y := fun w : WienerPath => fun s => w (t+s) - w t
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have hY : Measurable[MeasurableSpace.comap Y inferInstance] Y := Measurable.of_comap_le le_rfl
  have ha := path_meas (MeasurableSpace.comap X inferInstance) (stopAt t) fun u =>
      (measurable_pi_apply (⟨min u t,mem_Iic.mpr (min_le_right _ _)⟩ : Iic t)).comp hX
  have hb := path_meas (MeasurableSpace.comap Y inferInstance) (brownianIncrementPath t)
    fun u => (measurable_pi_apply u).comp hY
  have hi : IndepFun X Y wiener :=
    (DL.standardWienerPathLaw_isBrownian.indepFun_shift t).symm
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi ha.comap_le) hb.comap_le

/-- Restart a path using independent increments, subtracting the second
origin to ensure continuity even outside the support of Wiener measure. -/
def restartAt (t : ℝ≥0) (p : WienerPath × WienerPath) : WienerPath :=
  ⟨fun u => p.1 (min u t) + (p.2 (u-t) - p.2 0),by fun_prop⟩

theorem restartAt_measurable (t : ℝ≥0) : Measurable (restartAt t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval (min u t)).comp measurable_fst).add
    (((ContinuousMap.measurable_eval (u-t)).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd))

theorem restartAt_law (t : ℝ≥0) :
    MeasurePreserving (restartAt t) (wiener.prod wiener) wiener := by
  let F := Prod.map (stopAt t) (id : WienerPath → WienerPath)
  let D := fun w => (stopAt t w,brownianIncrementPath t w)
  have hD : Measurable D := (stopAt_measurable t).prodMk (shift_wiener t).measurable
  have h₁ : MeasurePreserving F (wiener.prod wiener) ((wiener.map (stopAt t)).prod wiener) :=
    (show MeasurePreserving (stopAt t) wiener _ from ⟨stopAt_measurable t,rfl⟩).prod
      (MeasurePreserving.id wiener)
  have he : wiener.map D = (wiener.prod wiener).map F := by
    rw [h₁.map_eq,(stop_shift_independent t).map_prod_eq_prod_map_map
      (stopAt_measurable t).aemeasurable (shift_wiener t).measurable.aemeasurable,(shift_wiener t).map_eq]
  have hf : restartAt t ∘ F = restartAt t := by
    funext p
    ext u
    simp [restartAt,stopAt,F]
  have hd : restartAt t ∘ D = id := by
    funext w
    ext u
    rcases le_total u t with h|h
    · simp [restartAt,D,brownianIncrementPath,stopAt,tsub_eq_zero_of_le h,min_eq_left h]
    · simp [restartAt,D,brownianIncrementPath,stopAt,min_eq_right h,add_tsub_cancel_of_le h]
  refine ⟨restartAt_measurable t,?_⟩
  have hr := congrArg (fun μ => Measure.map (restartAt t) μ) he
  change (wiener.map D).map _ = ((wiener.prod wiener).map F).map _ at hr
  rw [Measure.map_map (restartAt_measurable t) hD,Measure.map_map (restartAt_measurable t)
    h₁.measurable,hd,hf,Measure.map_id] at hr
  exact hr.symm

end
end StationaryHorizon
