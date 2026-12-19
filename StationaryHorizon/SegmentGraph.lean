import StationaryHorizon.SegmentDeficit
import StationaryHorizon.HausdorffSelection

open Set Filter TopologicalSpace
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {p q r v : SpaceTimePoint} {f : ℝ → ℝ} {a B : ℝ}

def Segment.graph (hf : Segment g p q f) : NonemptyCompacts SpaceTimePoint :=
  ⟨⟨(fun t => (f t,t)) '' Icc p.2 q.2,
    isCompact_Icc.image_of_continuousOn (hf.path.1.prodMk continuousOn_id)⟩,
    (nonempty_Icc.mpr hf.lt.le).image _⟩

theorem Segment.graph_iff (hf : Segment g p q f) :
    r ∈ hf.graph ↔ r.2 ∈ Icc p.2 q.2 ∧ f r.2 = r.1 := by
  change r ∈ (fun t => (f t,t)) '' Icc p.2 q.2 ↔ _
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,rfl⟩
  · rintro ⟨ht,he⟩
    exact ⟨r.2,ht,by simp [he]⟩

theorem Segment.graph_at (hf : Segment g p q f) {t : ℝ} (ht : t ∈ Icc p.2 q.2) :
    (f t,t) ∈ hf.graph := hf.graph_iff.mpr ⟨ht,rfl⟩

theorem Segment.deficit_bound (hf : Segment g p q f) (h : BusemannEvent g)
    (hr : r ∈ hf.graph) (hv : v ∈ hf.graph) (hlt : r.2 < v.2) :
    deficit g r v ≤ deficit g p q := by
  obtain ⟨ht,he⟩ := hf.graph_iff.mp hr
  obtain ⟨hu,he'⟩ := hf.graph_iff.mp hv
  have hw := hf.deficit_le h ht.1 hlt hu.2
  rwa [he,he',Prod.eta,Prod.eta] at hw

theorem BusemannEvent.segment_bound (h : BusemannEvent g) (ha : 0 ≤ a) (B : ℝ) :
    ∃ M : ℝ, a ≤ M ∧ ∀ {p q : SpaceTimePoint} {f : ℝ → ℝ} (hf : Segment g p q f),
      inBox a p → inBox a q → deficit g p q ≤ B → ∀ r ∈ hf.graph, inBox M r := by
  obtain ⟨M,_,hm⟩ := h.near_maxes_bound 0 .right ha B
  refine ⟨max M a,le_max_right _ _,?_⟩
  intro p q f hf hp hq hb r hr
  have ht := (hf.graph_iff.mp hr).1
  have ht' := abs_le.mpr ⟨(abs_le.mp hp.2).1.trans ht.1,ht.2.trans (abs_le.mp hq.2).2⟩
  refine ⟨?_,ht'.trans (le_max_right _ _)⟩
  rcases ht.1.eq_or_lt with he|he
  · have he' : r.1 = p.1 := (hf.graph_iff.mp hr).2.symm.trans ((congrArg f he.symm).trans hf.start)
    rw [he']
    exact hp.1.trans (le_max_right _ _)
  have hd := (hf.deficit_bound h (hf.graph_iff.mpr ⟨left_mem_Icc.mpr hf.lt.le,hf.start⟩) hr he).trans hb
  apply le_trans (b := M) _ (le_max_left _ _)
  apply hm p r.2 r.1 hp ht' he
  rw [Prod.eta]
  exact (sub_le_iff_le_add'.mp hd)

end
end StationaryHorizon
