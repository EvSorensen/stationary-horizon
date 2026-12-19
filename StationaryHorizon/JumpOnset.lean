import StationaryHorizon.JumpCover
import StationaryHorizon.Onset

open Filter MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal Topology

namespace StationaryHorizon

noncomputable section

/-- The forward half of the jump in direction ξ, based at the origin. -/
def forwardJump (g : ℝ → PinnedPath) (ξ : ℝ) : WienerPath :=
  ⟨fun t => g ξ t - leftProfile g ξ t, ((g ξ).val.continuous.comp NNReal.continuous_coe).sub
    ((leftProfile g ξ).continuous.comp NNReal.continuous_coe)⟩

/-- The default infimum of an empty set is excluded explicitly. -/
theorem onset_lt {w : WienerPath} (hm : Monotone w) {t : ℝ≥0} (ht : 0 < t) :
    (PositiveTimes w).Nonempty ∧ onset w < t ↔ 0 < w t := by
  constructor
  · rintro ⟨hne,hl⟩
    obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hne hl
    exact hs.2.trans_le (hm hst.le)
  intro h
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ 0 < w s :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht))
      ((w.continuous.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h))
  obtain ⟨s,hs,hst⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨⟨s,hs⟩,lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show s ∈ PositiveTimes w from hs)) hst⟩

variable {g : ℝ → PinnedPath}

def OrderedProfiles (g : ℝ → PinnedPath) : Prop :=
  ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x

theorem forwardJump_mono (hd : IsCadlag (fun t => (g t).val)) (ho : OrderedProfiles g)
    (ξ : ℝ) : Monotone (forwardJump g ξ) := by
  intro u v huv
  change g ξ u - leftProfile g ξ u ≤ g ξ v - leftProfile g ξ v
  linarith only [leftProfile_order hd ho ξ u v (NNReal.coe_le_coe.mpr huv)]

theorem forwardJump_onset (hd : IsCadlag (fun t => (g t).val)) (ho : OrderedProfiles g)
    (ξ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    (PositiveTimes (forwardJump g ξ)).Nonempty ∧ onset (forwardJump g ξ) < t ↔
      ξ ∈ incrementJumps g 0 t := by
  rw [onset_lt (forwardJump_mono hd ho ξ) ht]
  change 0 < g ξ t - leftProfile g ξ t ↔
    leftProfile g ξ t - leftProfile g ξ 0 < g ξ t - g ξ 0
  rw [leftProfile_zero hd,(g ξ).2,sub_zero,sub_zero,sub_pos]

end
end StationaryHorizon
