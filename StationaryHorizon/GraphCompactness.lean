import StationaryHorizon.GraphLimit
import StationaryHorizon.UniqueSegment

open Set Filter TopologicalSpace
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {f : ℝ → ℝ} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ} {A : NonemptyCompacts SpaceTimePoint}

theorem SegmentSequence.subseq (hs : SegmentSequence g p q P Q F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SegmentSequence g p q (P ∘ φ) (Q ∘ φ) (F ∘ φ) :=
  ⟨hs.lt,hs.left.comp hφ.tendsto_atTop,hs.right.comp hφ.tendsto_atTop,fun n => hs.seg (φ n)⟩

theorem SegmentSequence.subseq_limit (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hk : Tendsto (fun n => (hs.seg (φ n)).graph) atTop (𝓝 A)) :
    ∃ f, ∃ hf : Segment g p q f, hf.graph = A :=
  (hs.subseq hφ).graph_limit h hk

theorem SegmentSequence.extract (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ f, ∃ hf : Segment g p q f,
      Tendsto (fun n => (hs.seg (φ n)).graph) atTop (𝓝 hf.graph) := by
  obtain ⟨A,_,φ,hφ,hk⟩ := (hs.precompact h).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  obtain ⟨f,hf,rfl⟩ := hs.subseq_limit h hφ hk
  exact ⟨φ,hφ,f,hf,hk⟩

/-- If the limiting geodesic is unique, compactness implies convergence
without passing to a subsequence. -/
theorem SegmentSequence.unique_limit (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g)
    (hf : UniqueSegment g p q f) :
    Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 hf.graph) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra hn
  let K := closure (range fun n => (hs.seg n).graph) ∩ (Metric.ball hf.graph ε)ᶜ
  have hc : IsCompact K := (hs.precompact h).inter_right Metric.isOpen_ball.isClosed_compl
  have hk : ∃ᶠ n in atTop, (hs.seg n).graph ∈ K :=
    (show ∃ᶠ n in atTop, ¬ dist (hs.seg n).graph hf.graph < ε from not_eventually.mp hn).mono
      fun n ht => ⟨subset_closure (mem_range_self n),ht⟩
  obtain ⟨A,hA,φ,hφ,ha⟩ := hc.tendsto_subseq' hk
  obtain ⟨k,hg,rfl⟩ := hs.subseq_limit h hφ ha
  have eq : hg.graph = hf.graph := by
    apply SetLike.ext
    intro x
    rw [hg.graph_iff,hf.toSegment.graph_iff]
    exact and_congr_right fun ht => by rw [hf.unique k hg ht]
  apply hA.2
  rw [eq]
  exact Metric.mem_ball_self he

end StationaryHorizon
