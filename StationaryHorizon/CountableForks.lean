import StationaryHorizon.RayMeeting

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {s t : ℝ}

/-- At a fixed time distinct starting points give disjoint open gaps. -/
theorem OrderedEvent.countable_gaps (h : OrderedEvent g) (d : ℝ) (σ : BusemannSide)
    (hst : s < t) : {x : ℝ | HasFork g (x,s) d σ t}.Countable := by
  let A := {x : ℝ | HasFork g (x,s) d σ t}
  have hs (x : A) : ∃ q : ℚ, signedRay g d σ .left (x.val,s) t < q ∧
      (q : ℝ) < signedRay g d σ .right (x.val,s) t := exists_rat_btwn x.property
  choose q hq using hs
  have hm {x y : A} (hxy : x.val < y.val) : (q x : ℝ) < q y :=
    ((hq x).2.trans_le (h.cross_order d σ hxy hst)).trans (hq y).1
  have hi : Function.Injective q := by
    intro x y he
    have he' : (q x : ℝ) = q y := congrArg Rat.cast he
    exact Subtype.ext (le_antisymm (le_of_not_gt fun hw => (hm hw).ne he'.symm)
      (le_of_not_gt fun hw => (hm hw).ne he'))
  exact hi.countable

theorem OrderedEvent.countable_forks (h : OrderedEvent g) (s d : ℝ) (σ : BusemannSide) :
    {x : ℝ | Nonunique g (x,s) d σ}.Countable := by
  let A := fun t : ℚ => {x : ℝ | s < (t:ℝ) ∧ HasFork g (x,s) d σ t}
  have hc (t : ℚ) : (A t).Countable := by
    by_cases ht : s < (t:ℝ)
    · exact (h.countable_gaps d σ ht).mono fun _ hw => hw.2
    exact countable_empty.mono fun _ hw => (ht hw.1).elim
  apply (countable_iUnion hc).mono
  intro x hx
  obtain ⟨t,ht⟩ := Nonunique.rational_time hx h.toBusemannEvent
  exact mem_iUnion.mpr ⟨t,ht⟩

theorem OrderedEvent.countable_all_forks (h : OrderedEvent g) (s : ℝ) :
    {x : ℝ | ∃ d σ, Nonunique g (x,s) d σ}.Countable := by
  apply (countable_iUnion fun q : ℚ => h.countable_forks s q .right).mono
  intro x hx
  exact mem_iUnion.mpr ((h.rational_forks (x,s)).1.mp hx)

end StationaryHorizon
