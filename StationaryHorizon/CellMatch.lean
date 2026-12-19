import StationaryHorizon.MarkedBox

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

variable {g : ℝ → PinnedPath} {t k : ℝ≥0} {A : Set WienerPath} {a b : ℝ}

/-- A change at the observation point has a jump witness inside the
direction cell, including its right endpoint. -/
def ChangeWitness (g : ℝ → PinnedPath) (t : ℝ≥0) : Prop :=
  ∀ a b : ℝ, a < b → g a t ≠ g b t → (Ioc a b ∩ incrementJumps g 0 t).Nonempty

theorem CellMatch.exact_count (hm : CellMatch g t k a b)
    (hd : IsCadlag (fun d => (g d).val)) (ho : OrderedProfiles g)
    (ht : 0 < t) (hab : a < b) (hw : ChangeWitness g t)
    (hA : MeasurableSet A) (hk : ∀ w v : WienerPath, (∀ s ≤ k, w s = v s) → (w ∈ A ↔ v ∈ A)) :
    cellMark g t A a b = markedArrivals g (markedBox t a b A) := by
  rw [markedBox_count hd ho ht hA]
  by_cases h : g a t = g b t
  · have he : Ioc a b ∩ incrementJumps g 0 t = ∅ :=
      eq_empty_of_forall_notMem fun _ hξ => jump_right_strict hd ho hξ h
    simp [cellMark,indicator,h,he]
  obtain ⟨ξ,hξ⟩ := hw a b hab h
  rw [tsum_eq_single ξ]
  · have he : ∀ s ≤ t+k, rightIncrement (g a) (g b) s = forwardJump g ξ s := by
      intro s hs
      exact congrArg₂ (· - ·) (hm ξ hξ s hs).2 (hm ξ hξ s hs).1
    have hp := (onset_lt (rightIncrement_mono ho hab.le) ht).mp
      ((rightIncrement_change ho hab.le ht).mp h)
    have hv := hk _ _ (onsetMark_local ht hp he)
    unfold cellMark
    by_cases hmem : onsetMark (forwardJump g ξ) ∈ A
    · rw [indicator_of_mem (show g ∈ {f : ℝ → PinnedPath | f a t ≠ f b t ∧
        onsetMark (rightIncrement (f a) (f b)) ∈ A} from ⟨h,hv.mpr hmem⟩),
        indicator_of_mem (show ξ ∈ {d | d ∈ Ioc a b ∩ incrementJumps g 0 t ∧
          onsetMark (forwardJump g d) ∈ A} from ⟨hξ,hmem⟩)]
    · exact (indicator_of_notMem (fun hh => hmem (hv.mp hh.2)) _).trans
        (indicator_of_notMem (fun hh => hmem hh.2) _).symm
  · intro η hη
    exact indicator_of_notMem (fun hu => hη (hm.unique hd ho hu.1 hξ)) _

theorem markedBox_split (g : ℝ → PinnedPath) (t : ℝ) (hA : MeasurableSet A)
    {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    markedArrivals g (markedBox t a b A) =
      markedArrivals g (markedBox t a c A) + markedArrivals g (markedBox t c b A) := by
  have he : markedBox t a b A = markedBox t a c A ∪ markedBox t c b A := by
    unfold markedBox arrivalBox
    rw [← union_prod,← prod_union,Ioc_union_Ioc_eq_Ioc hac hcb]
  rw [he,measure_union _ (markedBox_measurable _ _ _ hA)]
  exact disjoint_left.mpr fun _ h₁ h₂ => h₂.1.2.1.not_ge h₁.1.2.2

end
end StationaryHorizon
