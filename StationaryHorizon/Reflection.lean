import StationaryHorizon.Tilt
import PathLaws.Brownian.KilledHalfLineAux

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

local notation "Paths" => C(ℝ≥0, ℝ)
local notation "Seg[" T "]" => C(Icc (0 : ℝ) (T : ℝ), ℝ)

def crossedBelow (T : ℝ≥0) (z : ℝ) : Set Seg[T] :=
  {p | (∃ u, p u = z) ∧ p (endTime T) < z}

theorem measurable_crossedBelow (T : ℝ≥0) (z : ℝ) : MeasurableSet (crossedBelow T z) := by
  have hc : IsClosed {p : Seg[T] | ∃ u, p u = z} := by
    have ho := ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_univ (X := Icc (0:ℝ) (T:ℝ))) (isClosed_singleton (x := z)).isOpen_compl
    apply isOpen_compl_iff.mp
    convert ho using 1
    ext p
    simp [MapsTo]
  exact hc.measurableSet.inter (measurableSet_lt (ContinuousMap.measurable_eval _) measurable_const)

theorem crossedBelow_preimage (T : ℝ≥0) (z : ℝ) :
    brownianChamberPath T 0 ⁻¹' crossedBelow T z =
      {w : Paths | hittingAfter (fun u (w : Paths) => z + (-1) * w u) ({0} : Set ℝ) 0 w ≤
        (T : WithTop ℝ≥0) ∧ w T < z} := by
  ext w
  have hc : Continuous (fun u => z + (-1) * w u) :=
    continuous_const.add (continuous_const.mul w.continuous)
  change ((∃ u, brownianChamberPath T 0 w u = z) ∧ 0 + w T < z) ↔ (_ ∧ _)
  rw [zero_add, hittingAfter_le_iff_hitBy _ _ isClosed_singleton _ _ hc]
  apply and_congr_left'
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.1,u.2.1⟩, u.2.2, ?_⟩
    change 0 + w ⟨u.1,u.2.1⟩ = z at hu
    change z + (-1)*w ⟨u.1,u.2.1⟩ = 0
    linarith
  · rintro ⟨u,hu,he⟩
    refine ⟨⟨u,u.2,hu⟩, ?_⟩
    change z + (-1)*w u = 0 at he
    change 0 + w u = z
    linarith

/-- On paths that hit z and return below it, reflection gives the
terminal law of 2z − W(T) restricted to W(T) > z. -/
theorem crossedBelow_endpoint (T : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    (wiener.restrict (brownianChamberPath T 0 ⁻¹' crossedBelow T z)).map (fun w => w T) =
      (wiener.restrict {w | z < w T}).map (fun w => 2*z - w T) := by
  ext S hs
  have hme : Measurable (fun w : Paths => 2*z - w T) :=
    measurable_const.sub (ContinuousMap.measurable_eval T)
  rw [Measure.map_apply (ContinuousMap.measurable_eval T) hs,
    Measure.map_apply hme hs,
    Measure.restrict_apply ((ContinuousMap.measurable_eval T) hs),
    Measure.restrict_apply (hme hs),
    crossedBelow_preimage]
  let A := Ioi (0:ℝ) ∩ (fun y => z-y) ⁻¹' S
  have hA : MeasurableSet A := measurableSet_Ioi.inter ((measurable_const.sub measurable_id) hs)
  have h := measure_hit_zero_endpoint_eq_neg_endpoint DL.standardWienerPathLaw
    DL.standardWienerPathLaw_isBrownian T z (-1) hz A hA inter_subset_left
  change wiener _ = wiener _ at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, A, mem_Ioi, neg_one_mul,
      ← sub_eq_add_neg, sub_pos, sub_sub_cancel]
    tauto
  · congr 1
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, A, mem_Ioi, neg_one_mul,
      ← sub_eq_add_neg, neg_sub, sub_pos, show z - (w T - z) = 2*z - w T by ring]
    tauto

theorem tiltWeight_reflect (T : ℝ≥0) (a x z : ℝ) :
    tiltWeight T a (2*z-x) = ENNReal.ofReal (Real.exp (2*a*z)) * tiltWeight T (-a) x := by
  unfold tiltWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem drift_reflection (T : ℝ≥0) (hT : 0 < (T:ℝ)) (a : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    wiener {w | addSlope T a (brownianChamberPath T 0 w) ∈ crossedBelow T z} =
      ENNReal.ofReal (Real.exp (2*a*z)) * wiener {w | z < w T - a * (T:ℝ)} := by
  let S : Set Seg[T] := {p | z < p (endTime T)}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)
  have he : {w | z < w T - a * (T:ℝ)} =
      {w | addSlope T (-a) (brownianChamberPath T 0 w) ∈ S} := by
    ext w
    change z < w T - a*(T:ℝ) ↔ z < (0 + w T) + -a*(T:ℝ)
    rw [zero_add, neg_mul, sub_eq_add_neg]
  have hS : brownianChamberPath T 0 ⁻¹' S = {w | z < w T} := by
    ext w
    change z < 0 + w T ↔ z < w T
    rw [zero_add]
  have hm := measurable_tiltWeight T
  have hme : Measurable (fun w : Paths => 2*z - w T) :=
    measurable_const.sub (ContinuousMap.measurable_eval T)
  rw [he, drift_event T hT a (measurable_crossedBelow T z), drift_event T hT (-a) hs, hS,
    ← lintegral_map (hm a) (ContinuousMap.measurable_eval T),
    crossedBelow_endpoint T hz, lintegral_map (hm a) hme]
  simp_rw [tiltWeight_reflect]
  exact lintegral_const_mul _ ((hm (-a)).comp (ContinuousMap.measurable_eval T))

end
end StationaryHorizon
