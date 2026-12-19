import StationaryHorizon.PassageMeasurable

open MeasureTheory Set PathLaws
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def PositiveTimes (w : WienerPath) : Set ℝ≥0 := {t | 0 < t ∧ 0 < w t}

def onset (w : WienerPath) := sInf (PositiveTimes w)

def onsetMark (w : WienerPath) := brownianIncrementPath (onset w) w

theorem open_positiveTimes (S : Set ℝ≥0) :
    IsOpen {w : WienerPath | ∃ t ∈ S, t ∈ PositiveTimes w} := by
  have he : {w : WienerPath | ∃ t ∈ S, t ∈ PositiveTimes w} =
      ⋃ t ∈ S ∩ Ioi 0, {w | 0 < w t} := by
    ext w
    simp only [mem_iUnion,mem_inter_iff,mem_Ioi,mem_ofPred_eq,PositiveTimes]
    exact ⟨fun ⟨t,hs,ht,hw⟩ => ⟨t,⟨hs,ht⟩,hw⟩,fun ⟨t,⟨hs,ht⟩,hw⟩ => ⟨t,hs,ht,hw⟩⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (continuous_eval_const t)

theorem onset_measurable : Measurable onset := by
  apply measurable_of_Iio
  intro a
  rcases eq_or_lt_of_le (show 0 ≤ a from zero_le) with h|h
  · subst a
    simp
  have he : onset ⁻¹' Iio a =
      {w : WienerPath | ∃ t ∈ univ, t ∈ PositiveTimes w}ᶜ ∪
      {w : WienerPath | ∃ t ∈ Iio a, t ∈ PositiveTimes w} := by
    ext w
    simp only [mem_preimage,mem_Iio,mem_union,mem_compl_iff,mem_ofPred_eq,
      mem_univ,true_and,onset]
    by_cases hp : (PositiveTimes w).Nonempty
    · rw [csInf_lt_iff (OrderBot.bddBelow _) hp]
      have hn : ∃ t, t ∈ PositiveTimes w := hp
      simp only [hn,not_true_eq_false,false_or]
      exact exists_congr fun _ => and_comm
    · rw [not_nonempty_iff_eq_empty.mp hp]
      simp [h]
  rw [he]
  exact (open_positiveTimes _).measurableSet.compl.union (open_positiveTimes _).measurableSet

theorem onsetMark_measurable : Measurable onsetMark :=
  measurable_path_shift.comp (onset_measurable.prodMk measurable_id)

theorem onset_characterization {w : WienerPath} {t : ℝ≥0}
    (hz : ∀ s ≤ t, w s = 0) (hp : ∀ s > t, 0 < w s) :
    onset w = t ∧ (PositiveTimes w).Nonempty := by
  have hn : (PositiveTimes w).Nonempty :=
    ⟨t+1,lt_of_le_of_lt zero_le (lt_add_one t),hp _ (lt_add_one t)⟩
  refine ⟨le_antisymm (le_of_not_gt ?_) (le_csInf hn ?_),hn⟩
  · intro he
    obtain ⟨y,hy,hy'⟩ := exists_between he
    exact hy'.not_ge (csInf_le (OrderBot.bddBelow _) (show y ∈ PositiveTimes w from
      ⟨lt_of_le_of_lt zero_le hy,hp y hy⟩))
  · intro y hy
    exact le_of_not_gt fun he => hy.2.ne' (hz _ he.le)

end
end StationaryHorizon
