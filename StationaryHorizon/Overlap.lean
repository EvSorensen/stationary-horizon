import StationaryHorizon.GraphCompactness
import StationaryHorizon.InteriorMeeting

open Set Filter
open scoped Topology

namespace StationaryHorizon

/-- The intervals may be empty for finitely many indices. Eventually
they contain any prescribed compact subinterval of the interior. -/
structure OverlapLimit (A : ℕ → Set ℝ) (s u : ℝ) : Prop where
  interval : ∀ n, OrdConnected (A n)
  cover : ∀ a b, s < a → b < u → ∀ᶠ n in atTop, Icc a b ⊆ A n
  left : Tendsto (fun n => sInf (A n)) atTop (𝓝 s)
  right : Tendsto (fun n => sSup (A n)) atTop (𝓝 u)

theorem overlap_of_cover {A : ℕ → Set ℝ} {s u : ℝ} (hs : s < u)
    (hb : ∀ n, A n ⊆ Icc s u) (ho : ∀ n, OrdConnected (A n))
    (hc : ∀ a b, s < a → b < u → ∀ᶠ n in atTop, Icc a b ⊆ A n) :
    OverlapLimit A s u := by
  have ht {a : ℝ} (ha : s < a) (hu : a < u) : ∀ᶠ n in atTop, a ∈ A n :=
    (hc a a ha hu).mono fun _ h => h (left_mem_Icc.mpr le_rfl)
  obtain ⟨a,ha,hu⟩ := exists_between hs
  refine ⟨ho,hc,tendsto_order.mpr ⟨?_,?_⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    filter_upwards [ht ha hu] with n hn
    exact hx.trans_le (le_csInf ⟨a,hn⟩ fun _ hy => (hb n hy).1)
  · intro x hx
    obtain ⟨b,hl,hr⟩ := exists_between (lt_min hx hs)
    filter_upwards [ht hl (lt_min_iff.mp hr).2] with n hn
    exact (csInf_le ⟨s,fun _ hy => (hb n hy).1⟩ hn).trans_lt (lt_min_iff.mp hr).1
  · intro x hx
    obtain ⟨b,hl,hr⟩ := exists_between (max_lt hx hs)
    filter_upwards [ht (max_lt_iff.mp hl).2 hr] with n hn
    exact (max_lt_iff.mp hl).1.trans_le (le_csSup ⟨u,fun _ hy => (hb n hy).2⟩ hn)
  · intro x hx
    filter_upwards [ht ha hu] with n hn
    exact (csSup_le ⟨a,hn⟩ fun _ hy => (hb n hy).2).trans_lt hx

variable {g : LandscapeField} {p q : SpaceTimePoint} {f : ℝ → ℝ} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ}

theorem SegmentSequence.overlap_limit (hs : SegmentSequence g p q P Q F) (hm : MeetingBound g)
    (hf : Segment g p q f) (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 hf.graph))
    (ho : ∀ n, OrdConnected (overlap (P n) (Q n) (F n) p q f)) :
    OverlapLimit (fun n => overlap (P n) (Q n) (F n) p q f) p.2 q.2 := by
  apply overlap_of_cover hs.lt (fun _ _ ht => ht.2.1) ho
  intro a b ha hb
  rcases le_or_gt a b with hab|hab
  · obtain ⟨x,hx,hxa⟩ := exists_between ha
    obtain ⟨y,hby,hy⟩ := exists_between hb
    filter_upwards [hs.meeting hm hf hk hx hxa (hab.trans_lt hb),
      hs.meeting hm hf hk (ha.trans_le hab) hby hy,hs.interior hx hy] with n hl hr hn
    obtain ⟨t,ht,et⟩ := hl
    obtain ⟨v,hv,ev⟩ := hr
    have hsub := Icc_subset_Icc hn.1 hn.2
    have hsub' := Icc_subset_Icc hx.le hy.le
    have ht' : t ∈ Icc x y := ⟨ht.1,(ht.2.trans hab).trans hby.le⟩
    have hv' : v ∈ Icc x y := ⟨(hxa.le.trans hab).trans hv.1,hv.2⟩
    exact (Icc_subset_Icc ht.2 hv.1).trans ((ho n).out
      (show t ∈ overlap (P n) (Q n) (F n) p q f from ⟨hsub ht',hsub' ht',et⟩)
      (show v ∈ overlap (P n) (Q n) (F n) p q f from ⟨hsub hv',hsub' hv',ev⟩))
  · exact .of_forall fun _ _ ht => (hab.not_ge (ht.1.trans ht.2)).elim

/-- Lemma B.12(i), conditional on the meeting estimate B.10. -/
theorem SegmentSequence.overlap_approximants (hs : SegmentSequence g p q P Q F)
    (h : BusemannEvent g) (hm : MeetingBound g) (hf : Segment g p q f)
    (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 hf.graph))
    (hu : ∀ n, UniqueSegment g (P n) (Q n) (F n)) :
    OverlapLimit (fun n => overlap (P n) (Q n) (F n) p q f) p.2 q.2 :=
  hs.overlap_limit hm hf hk fun n => (hu n).interval hf h

/-- Lemma B.12(ii), conditional on the meeting estimate B.10. -/
theorem SegmentSequence.overlap_unique (hs : SegmentSequence g p q P Q F)
    (h : BusemannEvent g) (hm : MeetingBound g) (hf : UniqueSegment g p q f) :
    OverlapLimit (fun n => overlap (P n) (Q n) (F n) p q f) p.2 q.2 := by
  apply hs.overlap_limit hm hf.toSegment (hs.unique_limit h hf)
  intro n
  rw [overlap_comm]
  exact hf.interval (hs.seg n) h

end StationaryHorizon
