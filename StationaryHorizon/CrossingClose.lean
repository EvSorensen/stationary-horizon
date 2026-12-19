import StationaryHorizon.CrossingSum
import StationaryHorizon.TanakaStep

open PathLaws Set
open scoped NNReal

namespace StationaryHorizon

variable {T : ℝ≥0} {w : WienerPath} {p : TimePartition T} {ε : ℝ}

/-- At most one cell of oscillation is lost in comparing a discrete
Tanaka sum to the running maximum of its signed driver. -/
theorem crossingSum_close_cell (k : Fin p.count) {u : ℝ≥0}
    (hl : (p.point k.castSucc).val ≤ u) (hr : u ≤ (p.point k.succ).val)
    (hmod : ∀ v ∈ Icc (p.point k.castSucc).val (p.point k.succ).val,
      |w v - w (p.point k.castSucc)| ≤ ε)
    (hi : |crossingSum p w (p.point k.castSucc) -
      recordValue (signPath p w) (p.point k.castSucc)| ≤ ε) :
    |crossingSum p w u - recordValue (signPath p w) u| ≤ ε := by
  have hh := crossingSum_rise p w k hl hr
  obtain ⟨ha,hb⟩ := abs_le.mp hi
  rw [abs_le]
  constructor
  · have he : recordValue (signPath p w) u ≤ crossingSum p w u + ε := by
      apply (recordValue_le _ _ _).mpr
      intro v hv
      rcases le_total v (p.point k.castSucc).val with h|h
      · linarith only [ha,hh.1,le_recordValue (signPath p w) h]
      have hd : |signPath p w v - signPath p w (p.point k.castSucc)| ≤ ε := by
        rw [signPath_cell p w k h (hv.trans hr),abs_mul,reverseSign_abs,one_mul]
        exact hmod v ⟨h,hv.trans hr⟩
      have hy : signPath p w (p.point k.castSucc) ≤ crossingSum p w (p.point k.castSucc) :=
        le_add_of_nonneg_left (abs_nonneg _)
      linarith only [hh.1,hy,(abs_le.mp hd).2]
    linarith only [he]
  · rcases hh.2 with he|he
    · have hm : recordValue (signPath p w) (p.point k.castSucc) ≤ recordValue (signPath p w) u :=
        (recordValue_le _ _ _).mpr fun _ hv => le_recordValue _ (hv.trans hl)
      linarith only [hb,he,hm]
    · unfold crossingSum
      linarith only [he,hmod u ⟨hl,hr⟩,le_recordValue (signPath p w) (le_refl u)]

theorem crossingSum_close (hw : w 0 = 0) (hε : 0 ≤ ε)
    (hmod : ∀ k : Fin p.count, ∀ v ∈ Icc (p.point k.castSucc).val (p.point k.succ).val,
      |w v - w (p.point k.castSucc)| ≤ ε) (u : Iic T) :
    |crossingSum p w u - recordValue (signPath p w) u| ≤ ε := by
  have h0 : |crossingSum p w 0 - recordValue (signPath p w) 0| ≤ ε := by
    have he : recordValue (signPath p w) 0 = signPath p w 0 :=
      le_antisymm ((recordValue_le _ _ _).mpr (fun v hv => by
        rw [le_antisymm hv zero_le])) (le_recordValue _ le_rfl)
    simpa [crossingSum,he,hw] using hε
  have hh (i : Fin (p.count+1)) :
      |crossingSum p w (p.point i) - recordValue (signPath p w) (p.point i)| ≤ ε := by
    induction i using Fin.induction with
    | zero => rw [p.first]; exact h0
    | succ k ih =>
      exact crossingSum_close_cell k (p.monotone_point (Fin.castSucc_le_succ k)) le_rfl (hmod k) ih
  rcases (zero_le : 0 ≤ u.val).eq_or_lt with he|he
  · rw [← he]
    exact h0
  obtain ⟨k,hk⟩ := p.exists_cell u he
  exact crossingSum_close_cell k hk.1.le hk.2 (hmod k) (hh _)

end StationaryHorizon
