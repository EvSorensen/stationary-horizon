import StationaryHorizon.Overlap

open Set Filter
open scoped Topology

namespace StationaryHorizon

/-- The hypothesis from B.12(i) used in Lemma B.14. -/
def ApproximantOverlap (g : LandscapeField) : Prop :=
  ∀ {p q : SpaceTimePoint} {P Q : ℕ → SpaceTimePoint} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hs : SegmentSequence g p q P Q F) (hf : Segment g p q f),
    Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 hf.graph) →
    (∀ n, UniqueSegment g (P n) (Q n) (F n)) →
    OverlapLimit (fun n => overlap (P n) (Q n) (F n) p q f) p.2 q.2

variable {g : LandscapeField} {s t u : ℝ}

theorem MeetingBound.approximants (hm : MeetingBound g) (h : BusemannEvent g) :
    ApproximantOverlap g :=
  fun hs hf hk hu => hs.overlap_approximants h hm hf hk hu

def sliceValues (g : LandscapeField) (s t u : ℝ) (K : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ K, ∃ y ∈ K, ∃ f, UniqueSegment g (x,s) (y,u) f ∧ f t = z}

/-- Lemma B.14 on the events specified there. Start with a sequence of
distinct values, avoiding any supposition that the limiting geodesic
between the limiting endpoints is unique. -/
theorem finite_slice (h : BusemannEvent g) (ho : ApproximantOverlap g)
    (hst : s < t) (htu : t < u) {K : Set ℝ} (hk : IsCompact K) :
    (sliceValues g s t u K).Finite := by
  by_contra hn
  let z := Set.Infinite.natEmbedding (sliceValues g s t u K) hn
  have hex (n : ℕ) : ∃ x ∈ K, ∃ y ∈ K, ∃ f,
      UniqueSegment g (x,s) (y,u) f ∧ f t = (z n).val := (z n).property
  choose X hx Y hy F hf he using hex
  obtain ⟨w,_,φ,hφ,hw⟩ := (hk.prod hk).tendsto_subseq
    (x := fun n => (X n,Y n)) (fun n => ⟨hx n,hy n⟩)
  let P := fun n => (X (φ n),s)
  let Q := fun n => (Y (φ n),u)
  have hs : SegmentSequence g (w.1,s) (w.2,u) P Q (F ∘ φ) :=
    ⟨hst.trans htu,((continuous_fst.tendsto w).comp hw).prodMk_nhds (tendsto_const_nhds (x := s)),
      ((continuous_snd.tendsto w).comp hw).prodMk_nhds (tendsto_const_nhds (x := u)),fun n => (hf (φ n)).toSegment⟩
  obtain ⟨ψ,hψ,f,hf',ht⟩ := hs.extract h
  have hc := ho (hs.subseq hψ) hf' ht (fun n => hf (φ (ψ n)))
  have hh : ∀ᶠ n in atTop, (z (φ (ψ n))).val = f t := by
    filter_upwards [hc.cover t t hst htu] with n ha
    exact (he _).symm.trans (ha (left_mem_Icc.mpr le_rfl)).2.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  exact (hφ (hψ (Nat.lt_succ_self N))).ne (z.injective (Subtype.ext
    ((hN N le_rfl).trans (hN (N+1) (Nat.le_succ N)).symm)))

end StationaryHorizon
