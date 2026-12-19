import StationaryHorizon.TanakaTransform
import StationaryHorizon.RecordPath

open PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

variable {T : ℝ≥0} (p : TimePartition T)

def signPath (w : WienerPath) := tanakaTransform p Finset.univ w

def crossingSum (w : WienerPath) (t : ℝ≥0) := |w t| + signPath p w t

theorem signPath_cell (w : WienerPath) (k : Fin p.count) {u : ℝ≥0}
    (hl : (p.point k.castSucc).val ≤ u) (hr : u ≤ (p.point k.succ).val) :
    signPath p w u - signPath p w (p.point k.castSucc) =
      reverseSign (w (p.point k.castSucc)) * (w u - w (p.point k.castSucc)) := by
  unfold signPath
  rw [tanakaTransform_apply,tanakaTransform_apply,add_sub_add_comm,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · have hle := hl.trans hr
    rw [min_eq_left hr,min_eq_right hl,min_eq_left hle,min_self]
    ring
  · intro i _ hik
    rcases hik.lt_or_gt with h|h
    · have hv : (p.point i.succ).val ≤ (p.point k.castSucc).val :=
        p.monotone_point (show i.succ ≤ k.castSucc from h)
      have hv' : (p.point i.castSucc).val ≤ (p.point k.castSucc).val :=
        (p.monotone_point (Fin.castSucc_le_succ i)).trans hv
      rw [min_eq_right (hv.trans hl),min_eq_right (hv'.trans hl),min_eq_right hv,
        min_eq_right hv',sub_self]
    · have hv : (p.point k.succ).val ≤ (p.point i.castSucc).val :=
        p.monotone_point (show k.succ ≤ i.castSucc from h)
      have hv' : u ≤ (p.point i.succ).val :=
        (hr.trans hv).trans (p.monotone_point (Fin.castSucc_le_succ i))
      rw [min_eq_left hv',min_eq_left (hr.trans hv),min_eq_left (hl.trans hv'),
        min_eq_left (hl.trans (hr.trans hv)),sub_self,sub_self,mul_zero,sub_self]
  · simp

theorem crossingSum_step (w : WienerPath) (k : Fin p.count) {u : ℝ≥0}
    (hl : (p.point k.castSucc).val ≤ u) (hr : u ≤ (p.point k.succ).val) :
    crossingSum p w u - crossingSum p w (p.point k.castSucc) =
      |w u| + reverseSign (w (p.point k.castSucc)) * w u := by
  have he : |w (p.point k.castSucc)| +
      reverseSign (w (p.point k.castSucc)) * w (p.point k.castSucc) = 0 := by
    unfold reverseSign
    split
    · rename_i h; rw [abs_of_nonneg h]; ring
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h)]; ring
  unfold crossingSum
  linarith only [he,signPath_cell p w k hl hr]

theorem crossingSum_rise (w : WienerPath) (k : Fin p.count) {u : ℝ≥0}
    (hl : (p.point k.castSucc).val ≤ u) (hr : u ≤ (p.point k.succ).val) :
    crossingSum p w (p.point k.castSucc) ≤ crossingSum p w u ∧
      (crossingSum p w u = crossingSum p w (p.point k.castSucc) ∨
        |w u| ≤ |w u - w (p.point k.castSucc)|) := by
  have hh := crossingSum_step p w k hl hr
  unfold reverseSign at hh
  have h₁ := le_abs_self (w u - w (p.point k.castSucc))
  have h₂ := neg_le_abs (w u - w (p.point k.castSucc))
  split at hh
  · rcases le_total 0 (w u) with h|h
    · rw [abs_of_nonneg h] at hh
      exact ⟨by linarith,Or.inl (by linarith)⟩
    · rw [abs_of_nonpos h] at hh ⊢
      exact ⟨by linarith,Or.inr (by linarith)⟩
  · rcases le_total 0 (w u) with h|h
    · rw [abs_of_nonneg h] at hh ⊢
      exact ⟨by linarith,Or.inr (by linarith)⟩
    · rw [abs_of_nonpos h] at hh
      exact ⟨by linarith,Or.inl (by linarith)⟩

end
end StationaryHorizon
