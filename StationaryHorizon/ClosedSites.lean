import StationaryHorizon.CrossingSites

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {R : ℝ} {lo hi : ℝ → ℝ}

theorem crossingSites_iff {z : ℝ} : z ∈ crossingSites R lo hi ↔
    |z| ≤ R - 1 ∧ (∀ y : ℝ, hi (max (-R) (min y z)) ≤ hi z) ∧
      (∀ y : ℝ, lo (min R (max y z)) ≤ lo z) := by
  constructor
  · rintro ⟨hz,hl,hr⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hz.trans (sub_le_self _ zero_le_one))
    exact ⟨hz,fun y => hl _ ⟨le_max_left _ _,max_le h₁ (min_le_right _ _)⟩,
      fun y => hr _ ⟨le_min h₂ (le_max_right _ _),min_le_left _ _⟩⟩
  · rintro ⟨hz,hl,hr⟩
    refine ⟨hz,fun y hy => ?_,fun y hy => ?_⟩
    · simpa only [min_eq_left hy.2,max_eq_right hy.1] using hl y
    · simpa only [max_eq_left hy.1,min_eq_right hy.2] using hr y

theorem isClosed_crossingSites {X : Type*} [TopologicalSpace X] {z : X → ℝ}
    {L H : X → ℝ → ℝ} (hz : Continuous z)
    (hl : ∀ f : X → ℝ, Continuous f → Continuous fun x => L x (f x))
    (hh : ∀ f : X → ℝ, Continuous f → Continuous fun x => H x (f x)) :
    IsClosed {x | z x ∈ crossingSites R (L x) (H x)} := by
  simp only [crossingSites_iff,ofPred_and,ofPred_forall]
  exact (isClosed_le hz.abs continuous_const).inter
    ((isClosed_iInter fun y => isClosed_le (hh _ (continuous_const.max (continuous_const.min hz)))
      (hh z hz)).inter (isClosed_iInter fun y => isClosed_le
        (hl _ (continuous_const.min (continuous_const.max hz))) (hl z hz)))

theorem compact_crossingSites (hl : Continuous lo) (hh : Continuous hi) :
    IsCompact (crossingSites R lo hi) := by
  have hc : IsClosed (crossingSites R lo hi) :=
    isClosed_crossingSites (z := id) (L := fun _ => lo) (H := fun _ => hi)
      continuous_id (fun _ hf => hl.comp hf) (fun _ hf => hh.comp hf)
  exact isCompact_Icc.of_isClosed_subset hc (fun _ h => abs_le.mp h.1)

end StationaryHorizon
