import StationaryHorizon.SegmentGraph
import StationaryHorizon.DeficitModulus

open Set Filter TopologicalSpace
open scoped Topology

namespace StationaryHorizon

structure SegmentSequence (g : LandscapeField) (p q : SpaceTimePoint)
    (P Q : ℕ → SpaceTimePoint) (F : ℕ → ℝ → ℝ) : Prop where
  lt : p.2 < q.2
  left : Tendsto P atTop (𝓝 p)
  right : Tendsto Q atTop (𝓝 q)
  seg : ∀ n, Segment g (P n) (Q n) (F n)

variable {g : LandscapeField} {p q : SpaceTimePoint} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ}

private theorem upper_bound {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    ∃ D : ℝ, ∀ᶠ n in atTop, x n ≤ D := by
  refine ⟨y+1,?_⟩
  exact (hx.eventually (gt_mem_nhds (lt_add_one y))).mono fun _ h => le_of_lt h

private theorem end_boxes (hs : SegmentSequence g p q P Q F) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ n in atTop, inBox a (P n) ∧ inBox a (Q n) := by
  obtain ⟨a,ha⟩ := upper_bound hs.left.norm
  obtain ⟨b,hb⟩ := upper_bound hs.right.norm
  refine ⟨max 0 (max a b),le_max_left _ _,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  exact ⟨inBox_iff.mpr (le_max_of_le_right (le_max_of_le_left hn)),
    inBox_iff.mpr (le_max_of_le_right (le_max_of_le_right hn'))⟩

private theorem def_bound (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g) :
    ∃ D : ℝ, ∀ᶠ n in atTop, deficit g (P n) (Q n) ≤ D := by
  apply upper_bound (y := deficit g p q)
  have hd := (h.deficit_continuousAt hs.lt).tendsto.comp (hs.left.prodMk_nhds hs.right)
  simpa only [Function.comp_def] using hd

theorem SegmentSequence.bounds (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g) :
    ∃ M D : ℝ, ∀ᶠ n in atTop, deficit g (P n) (Q n) ≤ D ∧
      ∀ r ∈ (hs.seg n).graph, inBox M r := by
  obtain ⟨a,ha,hpq⟩ := end_boxes hs
  obtain ⟨D,hd⟩ := def_bound hs h
  obtain ⟨M,_,hm⟩ := h.segment_bound ha D
  refine ⟨M,D,?_⟩
  filter_upwards [hpq,hd] with n hn hv
  exact ⟨hv,hm (hs.seg n) hn.1 hn.2 hv⟩

theorem SegmentSequence.modulus (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ r ∈ (hs.seg n).graph, ∀ v ∈ (hs.seg n).graph,
      dist r.2 v.2 < δ → dist r.1 v.1 < ε := by
  obtain ⟨M,D,hb⟩ := hs.bounds h
  obtain ⟨δ,hd,hw⟩ := h.short_deficit M D he
  refine ⟨δ,hd,?_⟩
  filter_upwards [hb] with n hn
  intro r hr v hv ht
  rw [Real.dist_eq] at ht
  rcases lt_trichotomy r.2 v.2 with hl|hl|hl
  · exact hw r v (hn.2 _ hr) (hn.2 _ hv) hl (by linarith only [(abs_lt.mp ht).1])
      (((hs.seg n).deficit_bound h hr hv hl).trans hn.1)
  · have hr' := ((hs.seg n).graph_iff.mp hr).2
    have hv' := ((hs.seg n).graph_iff.mp hv).2
    rw [← hr',← hv',hl,dist_self]
    exact he
  · rw [dist_comm]
    exact hw v r (hn.2 _ hv) (hn.2 _ hr) hl (abs_lt.mp ht).2
      (((hs.seg n).deficit_bound h hv hr hl).trans hn.1)

/-- Compactness of the family of graphs in the Hausdorff metric. -/
theorem SegmentSequence.precompact (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g) :
    IsCompact (closure (range fun n => (hs.seg n).graph)) := by
  obtain ⟨M,D,hb⟩ := hs.bounds h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let K := Metric.closedBall (0 : SpaceTimePoint) M
  let A := fun n => (hs.seg n).graph
  have hc : IsCompact {L : NonemptyCompacts SpaceTimePoint | (L : Set SpaceTimePoint) ⊆ K} :=
    NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  have hfin : IsCompact (A '' Iio N) := ((finite_Iio N).image A).isCompact
  apply (hfin.union hc).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hfin.union hc).isClosed
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with hn|hn
  · exact Or.inl ⟨n,hn,rfl⟩
  refine Or.inr ?_
  intro r hr
  change r ∈ Metric.closedBall (0 : SpaceTimePoint) M
  rw [Metric.mem_closedBall,dist_zero_right]
  exact inBox_iff.mp ((hN n hn).2 r hr)

end StationaryHorizon
