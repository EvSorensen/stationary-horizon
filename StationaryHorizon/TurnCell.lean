import StationaryHorizon.WienerRestart
import StationaryHorizon.CellRadius

open MeasureTheory Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def turnAt (t : ℝ≥0) (w : WienerPath) : WienerPath :=
  stopAt t w + stopAt t w - w

theorem turnAt_apply (t : ℝ≥0) (w : WienerPath) (u : ℝ≥0) :
    turnAt t w u = w (min u t) + w (min u t) - w u := rfl

theorem turnAt_preserves (t : ℝ≥0) : MeasurePreserving (turnAt t) wiener wiener := by
  have hm : Measurable (turnAt t) :=
    ((stopAt_measurable t).add (stopAt_measurable t)).sub measurable_id
  have he : turnAt t ∘ restartAt t =
      restartAt t ∘ Prod.map id (fun w : WienerPath => -w) := by
    funext p
    ext u
    simp [turnAt_apply,restartAt,tsub_eq_zero_of_le (min_le_right u t)]
    ring
  have hh := (restartAt_law t).comp ((MeasurePreserving.id wiener).prod wiener_neg_law)
  refine ⟨hm,?_⟩
  calc
    _ = ((wiener.prod wiener).map (restartAt t)).map (turnAt t) := by
      rw [(restartAt_law t).map_eq]
    _ = _ := by rw [Measure.map_map hm (restartAt_measurable _),he,hh.map_eq]

/-- Negative of the sign in Tanaka's formula, with value −1 at zero. -/
def reverseSign (x : ℝ) : ℝ := if 0 ≤ x then -1 else 1

theorem reverseSign_measurable : Measurable reverseSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

def turnCell (s t : ℝ≥0) (w : WienerPath) :=
  if 0 ≤ w s then turnAt t (turnAt s w) else w

theorem turnCell_apply {s t : ℝ≥0} (hst : s ≤ t) (w : WienerPath) (u : ℝ≥0) :
    turnCell s t w u = w u + (reverseSign (w s) - 1) * (w (min u t) - w (min u s)) := by
  unfold turnCell reverseSign
  split
  · rw [turnAt_apply,turnAt_apply,turnAt_apply,min_assoc,min_eq_right hst]
    ring
  · ring

theorem turnCell_preserves {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurePreserving (turnCell s t) wiener wiener := by
  let U := {w : WienerPath | 0 ≤ w s}
  have hu : MeasurableSet U := ContinuousMap.measurable_eval s measurableSet_Ici
  let R := turnAt t ∘ turnAt s
  have hr : MeasurePreserving R wiener wiener :=
    (turnAt_preserves t).comp (turnAt_preserves s)
  have he (w : WienerPath) : R w ∈ U ↔ w ∈ U := by
    change 0 ≤ turnAt t (turnAt s w) s ↔ 0 ≤ w s
    simp [turnAt_apply,min_eq_left hst]
  have hm : Measurable (turnCell s t) := hr.measurable.ite hu measurable_id
  refine ⟨hm,?_⟩
  ext S hs
  have hc : turnCell s t ⁻¹' S = R ⁻¹' (S ∩ U) ∪ (S \ U) := by
    ext w
    change (if 0 ≤ w s then R w else w) ∈ S ↔ R w ∈ S ∧ R w ∈ U ∨ w ∈ S ∧ w ∉ U
    rw [he]
    by_cases hw : 0 ≤ w s <;> simp [hw,U]
  have hd : Disjoint (R ⁻¹' (S ∩ U)) (S \ U) :=
    disjoint_left.mpr fun w hw hw' => hw'.2 ((he w).mp hw.2)
  rw [Measure.map_apply hm hs,hc,measure_union hd (hs.diff hu),
    hr.measure_preimage (hs.inter hu).nullMeasurableSet,measure_inter_add_sdiff _ hu]

end
end StationaryHorizon
