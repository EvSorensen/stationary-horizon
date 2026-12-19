import StationaryHorizon.JumpPoints
import StationaryHorizon.MarkGrid
import StationaryHorizon.OnsetLocal

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

variable {g : ℝ → PinnedPath} {t k : ℝ≥0} {A : Set WienerPath} {a b : ℝ}

def markedBox (t a b : ℝ) (A : Set WienerPath) := arrivalBox t a b ×ˢ A

theorem markedBox_measurable (t a b : ℝ) (hA : MeasurableSet A) :
    MeasurableSet (markedBox t a b A) := (arrivalBox_measurable _ _ _).prod hA

theorem markedBox_count (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    (ht : 0 < t) (hA : MeasurableSet A) (a b : ℝ) :
    markedArrivals g (markedBox t a b A) =
      ∑' ξ, {d | d ∈ Ioc a b ∩ incrementJumps g 0 t ∧ onsetMark (forwardJump g d) ∈ A}.indicator
        (fun _ => (1:ℝ≥0∞)) ξ := by
  rw [markedArrivals,jumpPoints_apply _ (markedBox_measurable _ _ _ hA)]
  apply tsum_congr
  intro ξ
  congr 2
  ext d
  simp only [markedBox,arrivalBox,mem_prod,mem_Iio,NNReal.coe_lt_coe,
    mem_inter_iff,← forwardJump_onset hd ho d ht]
  tauto

/-- The cell endpoints coincide with the left limit and the jump
value throughout the spatial window. -/
def CellMatch (g : ℝ → PinnedPath) (t k : ℝ≥0) (a b : ℝ) : Prop :=
  ∀ ξ ∈ Ioc a b ∩ incrementJumps g 0 t, ∀ s : ℝ≥0, s ≤ t+k →
    g a s = leftProfile g ξ s ∧ g b s = g ξ s

theorem jump_right_strict (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    {ξ : ℝ} (hξ : ξ ∈ Ioc a b ∩ incrementJumps g 0 t) : g a t ≠ g b t := by
  intro he
  have hh := jump_eq_of_equal hd ho hξ.1 he
  have hl := hξ.2
  change leftProfile g ξ t - leftProfile g ξ 0 < g ξ t - g ξ 0 at hl
  rw [hh,leftProfile_zero hd,(g ξ).2] at hl
  exact lt_irrefl _ hl

theorem CellMatch.unique (hm : CellMatch g t k a b)
    (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    {ξ η : ℝ} (hξ : ξ ∈ Ioc a b ∩ incrementJumps g 0 t)
    (hη : η ∈ Ioc a b ∩ incrementJumps g 0 t) : ξ = η := by
  rcases lt_trichotomy ξ η with h|h|h
  · exact (jump_right_strict hd ho (a := ξ) (b := b) ⟨⟨h,hη.1.2⟩,hη.2⟩
      (hm ξ hξ t (le_add_of_nonneg_right zero_le)).2.symm).elim
  · exact h
  · exact (jump_right_strict hd ho (a := η) (b := b) ⟨⟨h,hξ.1.2⟩,hξ.2⟩
      (hm η hη t (le_add_of_nonneg_right zero_le)).2.symm).elim

end
end StationaryHorizon
