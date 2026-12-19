import StationaryHorizon.LastCommon
import StationaryHorizon.SignEquivalence
import StationaryHorizon.FiniteAgreement
import StationaryHorizon.CountableForks

open Set

namespace StationaryHorizon

def VariationSet (F : ℝ → ℝ) : Set ℝ :=
  {x | ∀ ε > 0, F (x-ε) < F (x+ε)}

variable {g : LandscapeField} {x s d : ℝ} {p : SpaceTimePoint}

theorem SplitAt.extremes (hs : SplitAt g p d) (h : RayEvent g) {t : ℝ} (ht : p.2 < t) :
    signedRay g d .left .left p t < signedRay g d .right .right p t := by
  obtain ⟨f,k,hf,hk,he⟩ := hs
  obtain ⟨ha,hb⟩ := hf.between h ht.le
  obtain ⟨hc,hd⟩ := hk.between h ht.le
  exact lt_of_not_ge fun hn => he t ht
    (le_antisymm (hb.trans (hn.trans hc)) (hd.trans (hn.trans ha)))

/-- Flatness of the gap on both sides gives two pairs of common initial
segments. The pair on the left controls the leftmost choices at x. -/
theorem OrderedEvent.flat_prefix (h : OrderedEvent g)
    (hx : x ∉ VariationSet (directionGap g s d)) :
    ∃ T > s, ∀ t ∈ Icc s T, ∀ S, signedRay g d .left S (x,s) t = signedRay g d .right S (x,s) t := by
  unfold VariationSet at hx
  simp only [mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨ε,he,ha⟩ := hx
  have hl := sub_lt_self x he
  have hr := lt_add_of_pos_right x he
  have hm := h.gap_mono s d
  have aux {a b : ℝ} (hab : a < b) (heq : directionGap g s d a = directionGap g s d b) :
      SharedPoint g a b s d .left d .right := by
    apply (h.sign_equivalence s d hab).1.mp
    exact by_contra fun hn => ((h.jump_iff a b s).mp hn) heq
  obtain ⟨t,ht,h₁,h₂,he₁⟩ := aux hl (le_antisymm (hm hl.le) ((hm hr.le).trans ha))
  obtain ⟨u,hu,_,_,he₂⟩ := aux hr (le_antisymm (hm hr.le) (ha.trans (hm hl.le)))
  have h₃ : signedRay g d .left .left (x,s) t = signedRay g d .right .left (x,s) t :=
    h₁.1.1.2.symm.trans (he₁.trans h₂.1.1.2)
  refine ⟨min t u,lt_min ht hu,?_⟩
  intro v hv S
  cases S with
  | left => exact h.same_prefix (p := (x,s)) ht h₃ ⟨hv.1,le_min_iff.mp hv.2 |>.1⟩
  | right => exact h.same_prefix (p := (x,s)) hu he₂ ⟨hv.1,le_min_iff.mp hv.2 |>.2⟩

theorem OrderedEvent.side_variation (h : OrderedEvent g) {S : BusemannSide}
    (hs : SideSplit g (x,s) d S) : x ∈ VariationSet (directionGap g s d) := by
  by_contra hx
  obtain ⟨t,ht,he⟩ := h.flat_prefix hx
  exact hs t ht (he t (right_mem_Icc.mpr ht.le) S)

theorem OrderedEvent.split_extra (h : OrderedEvent g)
    (hs : SplitAt g (x,s) d) (hx : x ∉ VariationSet (directionGap g s d)) :
    ImmediateSplit g (x,s) d .left ∧ ImmediateSplit g (x,s) d .right := by
  obtain ⟨T,hT,he⟩ := h.flat_prefix hx
  constructor
  · refine ⟨T,hT,fun t ht => ?_⟩
    unfold HasFork
    rw [he t (Ioo_subset_Icc_self ht) .right]
    exact hs.extremes h.toRayEvent ht.1
  · refine ⟨T,hT,fun t ht => ?_⟩
    unfold HasFork
    rw [← he t (Ioo_subset_Icc_self ht) .left]
    exact hs.extremes h.toRayEvent ht.1

theorem OrderedEvent.countable_extra (h : OrderedEvent g) (s d : ℝ) :
    ({x : ℝ | SplitAt g (x,s) d} \ VariationSet (directionGap g s d)).Countable :=
  (h.countable_forks s d .left).mono fun _ hx => (h.split_extra hx.1 hx.2).1.nonunique

end StationaryHorizon
