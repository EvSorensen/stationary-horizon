import StationaryHorizon.TurnCell
import PathLaws.StochasticIntegral.PartitionLimits

open MeasureTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

variable {T : ℝ≥0} (p : TimePartition T)

/-- Turn precisely the cells selected by S, using the sign at
the left endpoint of each cell of the original path. -/
def tanakaTransform (S : Finset (Fin p.count)) (w : WienerPath) : WienerPath :=
  w + ∑ k ∈ S, (reverseSign (w (p.point k.castSucc)) - 1) •
    (stopAt (p.point k.succ) w - stopAt (p.point k.castSucc) w)

theorem tanakaTransform_apply (S : Finset (Fin p.count)) (w : WienerPath) (u : ℝ≥0) :
    tanakaTransform p S w u = w u + ∑ k ∈ S, (reverseSign (w (p.point k.castSucc)) - 1) *
      (w (min u (p.point k.succ).val) - w (min u (p.point k.castSucc).val)) := by
  simp [tanakaTransform,ContinuousMap.sum_apply,stopAt]

theorem tanakaTransform_before {k : Fin p.count} {S : Finset (Fin p.count)}
    (hk : ∀ i ∈ S, k < i) (w : WienerPath) {t : ℝ≥0} (ht : t ≤ (p.point k.succ).val) :
    tanakaTransform p S w t = w t := by
  rw [tanakaTransform_apply]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i hi => ?_)
  have he : t ≤ (p.point i.castSucc).val :=
    ht.trans (p.monotone_point (show k.succ ≤ i.castSucc from hk i hi))
  have hf : t ≤ (p.point i.succ).val :=
    he.trans (p.monotone_point (Fin.castSucc_le_succ i))
  rw [min_eq_left he,min_eq_left hf,sub_self,mul_zero]

theorem tanakaTransform_preserves (S : Finset (Fin p.count)) :
    MeasurePreserving (tanakaTransform p S) wiener wiener := by
  induction S using Finset.induction_on_min with
  | empty =>
    have he : tanakaTransform p ∅ = id := by funext w; simp [tanakaTransform]
    rw [he]
    exact MeasurePreserving.id _
  | insert k S hk ih =>
    let s := (p.point k.castSucc).val
    let t := (p.point k.succ).val
    have hst : s ≤ t := p.monotone_point (Fin.castSucc_le_succ k)
    have hnot : k ∉ S := fun h => (hk k h).false
    have he : tanakaTransform p (insert k S) = turnCell s t ∘ tanakaTransform p S := by
      funext w
      ext u
      rw [Function.comp_apply,turnCell_apply hst,tanakaTransform_before p hk w hst,
        tanakaTransform_before p hk w (show min u t ≤ t from min_le_right _ _),
        tanakaTransform_before p hk w ((min_le_right u s).trans hst),
        tanakaTransform_apply,tanakaTransform_apply,Finset.sum_insert hnot]
      dsimp [s,t]
      ring
    rw [he]
    exact (turnCell_preserves hst).comp ih

end
end StationaryHorizon
