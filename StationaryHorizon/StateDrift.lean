import StationaryHorizon.Drift
import StationaryHorizon.SheetCadlag

open Set Filter MeasureTheory PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

def pathSlope (p : C(ℝ, ℝ)) := slopeAt (fun x => (p x : EReal))

theorem continuous_pathSlope (x : ℝ) : Continuous (fun p => pathSlope p x) := by
  simp only [pathSlope,slopeAt_real]
  exact EReal.continuous_coe_iff.mpr ((continuous_eval_const x).div_const x)

theorem measurable_slope_extrema (l : Filter ℝ) [l.IsCountablyGenerated] :
    Measurable (fun p : C(ℝ, ℝ) => limsup (pathSlope p) l) ∧
    Measurable (fun p : C(ℝ, ℝ) => liminf (pathSlope p) l) := by
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  simp only [hs.1.limsup_eq_iInf_iSup,hs.1.liminf_eq_iSup_iInf,iInf_true,iSup_true]
  constructor
  · apply Measurable.iInf
    intro n
    apply LowerSemicontinuous.measurable
    exact lowerSemicontinuous_iSup fun x =>
      lowerSemicontinuous_iSup fun _ => (continuous_pathSlope x).lowerSemicontinuous
  · apply Measurable.iSup
    intro n
    apply UpperSemicontinuous.measurable
    exact upperSemicontinuous_iInf fun x =>
      upperSemicontinuous_iInf fun _ => (continuous_pathSlope x).upperSemicontinuous

/-- In Y the upper slope on the right and the lower slope on the left
must also be finite on the side where no limiting slope is prescribed. -/
def StateDrift (p : C(ℝ, ℝ)) (d : ℝ) : Prop :=
  PrescribedDrift (fun x => (p x : EReal)) d ∧
    ⊥ < limsup (pathSlope p) atTop ∧ liminf (pathSlope p) atBot < ⊤

theorem measurableSet_stateDrift (d : ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) | StateDrift p d} := by
  have ht := measurable_slope_extrema atTop
  have hb := measurable_slope_extrema atBot
  have hlim (l : Filter ℝ) [l.IsCountablyGenerated] [l.NeBot] :
      MeasurableSet {p : C(ℝ, ℝ) | Tendsto (pathSlope p) l (𝓝 ((2*d : ℝ) : EReal))} := by
    have he (p : C(ℝ, ℝ)) : Tendsto (pathSlope p) l (𝓝 ((2*d : ℝ) : EReal)) ↔
        liminf (pathSlope p) l = ((2*d : ℝ) : EReal) ∧
        limsup (pathSlope p) l = ((2*d : ℝ) : EReal) :=
      ⟨fun h => ⟨h.liminf_eq,h.limsup_eq⟩,fun h => tendsto_of_liminf_eq_limsup h.1 h.2⟩
    simp only [he,ofPred_and]
    exact (measurableSet_eq_fun (measurable_slope_extrema l).2 measurable_const).inter
      (measurableSet_eq_fun (measurable_slope_extrema l).1 measurable_const)
  simp only [StateDrift,PrescribedDrift,ofPred_and]
  refine MeasurableSet.inter ?_ ((measurableSet_lt measurable_const ht.1).inter
    (measurableSet_lt hb.2 measurable_const))
  rcases lt_trichotomy d 0 with hn|hz|hp
  · simp only [hn.ne,hn.not_gt,hn,false_implies,true_implies,ofPred_true,univ_inter,ofPred_and]
    exact (hlim atBot).inter (measurableSet_lt ht.1 measurable_const)
  · simp only [hz,lt_self_iff_false,false_implies,true_implies,ofPred_true,inter_univ,ofPred_and]
    exact (measurableSet_le ht.1 measurable_const).inter (measurableSet_le measurable_const hb.2)
  · simp only [hp.ne',hp.not_gt,hp,false_implies,true_implies,ofPred_true,univ_inter,inter_univ,ofPred_and]
    exact (hlim atTop).inter (measurableSet_lt measurable_const hb.2)

end
end StationaryHorizon
