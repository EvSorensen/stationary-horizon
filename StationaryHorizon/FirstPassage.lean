import StationaryHorizon.CapHit
import StationaryHorizon.RecordPath

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def Reaches (w : WienerPath) (a : ℝ) : Prop := ∃ t, a ≤ w t

/-- The value on a path without a hit is immaterial. All restart
statements restrict to the event of a finite hit. -/
def barrierTime (w : WienerPath) (a : ℝ) := sInf {t | a ≤ w t}

variable {w : WienerPath} {a : ℝ} {t T : ℝ≥0}

theorem passage_le (ht : a ≤ w t) : barrierTime w a ≤ t :=
  csInf_le (OrderBot.bddBelow _) ht

theorem Reaches.at_passage (h : Reaches w a) : a ≤ w (barrierTime w a) := by
  have hc : IsClosed {t | a ≤ w t} := isClosed_le continuous_const w.continuous
  exact hc.csInf_mem (show {t | a ≤ w t}.Nonempty from h) (OrderBot.bddBelow _)

theorem Reaches.eq_passage (h : Reaches w a) (hw : w 0 < a) : w (barrierTime w a) = a := by
  by_contra he
  have hp : 0 < barrierTime w a := lt_of_le_of_ne zero_le (by
    intro hz
    have hh := h.at_passage
    rw [← hz] at hh
    exact hw.not_ge hh)
  have hh : a < w (barrierTime w a) := lt_of_le_of_ne h.at_passage (Ne.symm he)
  obtain ⟨u,hu,hu'⟩ := (intermediate_value_Icc hp.le w.continuous.continuousOn
    (show a ∈ Icc (w 0) (w (barrierTime w a)) from ⟨hw.le,hh.le⟩))
  exact he ((congrArg w (le_antisymm (passage_le hu'.ge) hu.2)).trans hu')

theorem Reaches.passage_pos (h : Reaches w a) (hw : w 0 < a) : 0 < barrierTime w a :=
  lt_of_le_of_ne zero_le fun he => hw.ne (by rw [he,h.eq_passage hw])

theorem recordValue_attained (w : WienerPath) (t : ℝ≥0) :
    ∃ u ≤ t, recordValue w t = w u := by
  have hc : IsCompact (Iic t) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn nonempty_Iic w.continuous.continuousOn
  exact ⟨u,hu,le_antisymm ((recordValue_le w t _).mpr (fun _ hv => hm hv)) (le_recordValue w hu)⟩

theorem hit_by_iff : a ≤ recordValue w t ↔ Reaches w a ∧ barrierTime w a ≤ t := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := recordValue_attained w t
    have ha := h.trans_eq he
    exact ⟨⟨u,ha⟩,(passage_le ha).trans hu⟩
  exact fun h => h.1.at_passage.trans (le_recordValue w h.2)

theorem capHit_eq {α : ℝ} (h : Reaches (driftDriver α w) a)
    (ht : barrierTime (driftDriver α w) a ≤ T) : capHit α a T w = barrierTime (driftDriver α w) a := by
  have hx : w ∈ hitBy (driveAt α) (Ici a) T := ⟨_,ht,h.at_passage⟩
  have hy := hittingBtwn_mem_of_isClosed_provider _ _ _ _ isClosed_Ici
    (driftDriver α w).continuous hx
  apply le_antisymm
  · exact hittingBtwn_le_of_mem (u := driveAt α) (s := Ici a) (ω := w) zero_le ht h.at_passage
  · exact passage_le (w := driftDriver α w) hy

end
end StationaryHorizon
