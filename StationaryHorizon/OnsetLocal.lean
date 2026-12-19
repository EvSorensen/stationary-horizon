import StationaryHorizon.MarkTest
import StationaryHorizon.JumpOnset

open MeasureTheory Set
open scoped NNReal

namespace StationaryHorizon

theorem onset_local_le {w v : WienerPath} {t : ℝ≥0} (ht : 0 < t) (hw : 0 < w t)
    (hv : 0 < v t) (he : ∀ s ≤ t, w s = v s) : onset w ≤ onset v := by
  apply le_csInf (show (PositiveTimes v).Nonempty from ⟨t,ht,hv⟩)
  intro s hs
  have hh : t ∈ PositiveTimes w := ⟨ht,hw⟩
  rcases le_total s t with h|h
  · exact csInf_le (OrderBot.bddBelow _) (show s ∈ PositiveTimes w from
      ⟨hs.1,(he s h).symm ▸ hs.2⟩)
  exact (csInf_le (OrderBot.bddBelow _) hh).trans h

theorem onsetMark_local {w v : WienerPath} {t : ℝ≥0} (ht : 0 < t) (hw : 0 < w t)
    {k : ℝ≥0} (he : ∀ s ≤ t+k, w s = v s) :
    ∀ s ≤ k, onsetMark w s = onsetMark v s := by
  have h (s : ℝ≥0) (hs : s ≤ t) := he s (hs.trans (le_add_of_nonneg_right zero_le))
  have hv : 0 < v t := (h _ le_rfl) ▸ hw
  have ha := le_antisymm (onset_local_le ht hw hv h)
    (onset_local_le ht hv hw fun s hs => (h s hs).symm)
  have hb : onset w ≤ t :=
    csInf_le (OrderBot.bddBelow _) (show t ∈ PositiveTimes w from ⟨ht,hw⟩)
  intro s hs
  change w (onset w+s) - w (onset w) = v (onset v+s) - v (onset v)
  rw [← ha,he _ (add_le_add hb hs),h _ hb]

end StationaryHorizon
