import StationaryHorizon.GapPropagation
import StationaryHorizon.DenseJumps
import StationaryHorizon.JumpEncoding
import Mathlib.Topology.DiscreteSubset

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {P : ProbabilityMeasure LandscapeField}

/-- No accumulation points, including outside the set. -/
theorem BusemannEvent.discrete_jumps (h : BusemannEvent g) (p q : SpaceTimePoint) :
    IsClosed (directionJumps g p q) ∧ IsDiscrete (directionJumps g p q) := by
  rw [isClosed_and_discrete_iff]
  intro d
  rw [disjoint_principal_right]
  obtain ⟨ε,he,hw⟩ := h.steps.compact_stick d {(p,q)} isCompact_singleton
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (sub_lt_self d he) (lt_add_of_pos_right d he)),self_mem_nhdsWithin] with e he' hn
  intro hj
  rcases lt_or_gt_of_ne (show e ≠ d from hn) with hl|hr
  · exact hj ((hw .left e ⟨he'.1,hl⟩ .left (p,q) rfl).trans
      (hw .left e ⟨he'.1,hl⟩ .right (p,q) rfl).symm)
  · exact hj ((hw .right e ⟨hr,he'.2⟩ .left (p,q) rfl).trans
      (hw .right e ⟨hr,he'.2⟩ .right (p,q) rfl).symm)

theorem jumpTests_injective : Set.InjOn jumpTests {S : Set ℝ | IsClosed S} := by
  have aux (S T : Set ℝ) (ht : IsClosed T) (he : jumpTests S = jumpTests T) : S ⊆ T := by
    intro x hx
    by_contra hn
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht.isOpen_compl.mem_nhds hn)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ha
    obtain ⟨s,hs',hs''⟩ := exists_rat_btwn hb
    have h₁ : (Ioo (r:ℝ) (s:ℝ) ∩ S).Nonempty := ⟨x,⟨hr',hs'⟩,hx⟩
    have h₂ : ¬ (Ioo (r:ℝ) (s:ℝ) ∩ T).Nonempty := by
      rintro ⟨z,⟨hz,hz'⟩,hz''⟩
      exact hs ⟨hr.trans hz,hz'.trans hs''⟩ hz''
    simpa [jumpTests,h₁,h₂] using congrFun he (r,s)
  exact fun S hS T hT he => (aux S T hT he).antisymm (aux T S hS he.symm)

/-- The same event works even if the sequence is chosen after seeing
the landscape and visits both ends of the line. -/
theorem exceptional_union (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ t x : ℝ, ∀ z : ℕ → ℝ, Tendsto (fun n => |z n|) atTop atTop →
      {d | Exceptional (landscapeValue g) d} = ⋃ n, directionJumps g (z n,t) (x,t) := by
  filter_upwards [busemann_event hp,exceptional_iff_tails hp] with g h ht
  intro t x z hz
  ext d
  constructor
  · intro hd
    have hh := (ht d).mp hd t
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hh.1.eventually (eventually_gt_atTop (directionGap g t d x)))
    obtain ⟨b,hb⟩ := eventually_atBot.mp (hh.2.eventually (eventually_lt_atBot (directionGap g t d x)))
    obtain ⟨n,hn⟩ := (hz.eventually (eventually_ge_atTop (max a (-b)))).exists
    refine mem_iUnion.mpr ⟨n,(h.jump_iff x (z n) t).mpr ?_⟩
    rcases le_total 0 (z n) with h₀|h₀
    · rw [abs_of_nonneg h₀] at hn
      exact (ha _ (le_of_max_le_left hn)).ne
    · rw [abs_of_nonpos h₀] at hn
      exact (hb _ (neg_le_neg_iff.mp (le_of_max_le_right hn))).ne'
  · intro hd
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    exact ⟨_,_,hn⟩

theorem exceptional_description (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, let S := {d | Exceptional (landscapeValue g) d};
      S.Countable ∧ S.Infinite ∧ Dense S ∧ ∀ q : ℚ, (q:ℝ) ∉ S := by
  filter_upwards [busemann_event hp,exceptional_dense hp,
    ae_all_iff.mpr fun q : ℚ => nonexceptional_ae hp q] with g h hd hn
  refine ⟨h.exceptional_countable,?_,hd,hn⟩
  intro hf
  have hm := hd ((0:ℚ):ℝ)
  rw [hf.isClosed.closure_eq] at hm
  exact hn 0 hm

end StationaryHorizon
