import StationaryHorizon.FirstPassage

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- Path and level are both variable, so this can be used with an
independent initial gap. -/
theorem measurable_reaches : MeasurableSet {p : WienerPath × ℝ | Reaches p.1 p.2} := by
  have he : {p : WienerPath × ℝ | Reaches p.1 p.2} =
      ⋃ n : ℕ, {p | p.2 ≤ recordValue p.1 n} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,hit_by_iff]
    exact ⟨fun h => (exists_nat_ge (barrierTime p.1 p.2)).imp fun _ hn => ⟨h,hn⟩,
      fun ⟨_,h,_⟩ => h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_le measurable_snd
    ((ContinuousMap.measurable_eval (n:ℝ≥0)).comp (recordPath_measurable.comp measurable_fst))

theorem measurable_passage : Measurable (Function.uncurry barrierTime) := by
  apply measurable_of_Iic
  intro t
  have he : Function.uncurry barrierTime ⁻¹' Iic t =
      {p : WienerPath × ℝ | Reaches p.1 p.2}ᶜ ∪ {p | p.2 ≤ recordValue p.1 t} := by
    ext p
    change barrierTime p.1 p.2 ≤ t ↔ ¬ Reaches p.1 p.2 ∨ p.2 ≤ recordValue p.1 t
    rw [hit_by_iff]
    by_cases hp : Reaches p.1 p.2
    · simp [hp]
    have hn : {s | p.2 ≤ p.1 s} = ∅ := eq_empty_of_forall_notMem fun s hs => hp ⟨s,hs⟩
    simp [barrierTime,hn,hp]
  rw [he]
  exact measurable_reaches.compl.union (measurableSet_le measurable_snd
    ((ContinuousMap.measurable_eval t).comp (recordPath_measurable.comp measurable_fst)))

theorem measurable_path_shift :
    Measurable (fun p : ℝ≥0 × WienerPath => brownianIncrementPath p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((continuous_snd.eval (continuous_fst.add continuous_const)).sub
    (continuous_snd.eval continuous_fst)).measurable

def firstShift (α a : ℝ) (w : WienerPath) :=
  brownianIncrementPath (barrierTime (driftDriver α w) a) w

theorem passage_measurable (α a : ℝ) : Measurable (fun w => barrierTime (driftDriver α w) a) :=
  measurable_passage.comp ((measurable_driftDriver α).prodMk measurable_const)

theorem firstShift_measurable (α a : ℝ) : Measurable (firstShift α a) :=
  measurable_path_shift.comp ((passage_measurable α a).prodMk measurable_id)

end
end StationaryHorizon
