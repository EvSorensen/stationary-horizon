import StationaryHorizon.SegmentSequence

open Filter Set TopologicalSpace
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ} {A : NonemptyCompacts SpaceTimePoint}

set_option maxHeartbeats 850000 in
theorem SegmentSequence.times (hs : SegmentSequence g p q P Q F)
    (h : BusemannEvent g) (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 A)) :
    p ∈ A ∧ q ∈ A ∧ ∀ t : ℝ, t ∈ Icc p.2 q.2 ↔ ∃ x : ℝ, (x,t) ∈ A := by
  have hp : p ∈ A := hausdorff_mem hk hs.left (.of_forall fun n =>
    (hs.seg n).graph_iff.mpr ⟨left_mem_Icc.mpr (hs.seg n).lt.le,(hs.seg n).start⟩)
  have hq : q ∈ A := hausdorff_mem hk hs.right (.of_forall fun n =>
    (hs.seg n).graph_iff.mpr ⟨right_mem_Icc.mpr (hs.seg n).lt.le,(hs.seg n).finish⟩)
  have hl := (continuous_snd.tendsto p).comp hs.left
  have hr := (continuous_snd.tendsto q).comp hs.right
  refine ⟨hp,hq,fun t => ⟨?_,?_⟩⟩
  · intro ht
    rcases ht.1.eq_or_lt with rfl|ht₁
    · exact ⟨p.1,hp⟩
    rcases ht.2.eq_or_lt with rfl|ht₂
    · exact ⟨q.1,hq⟩
    have hv : ∀ᶠ n in atTop, (F n t,t) ∈ (hs.seg n).graph := by
      filter_upwards [hl.eventually (gt_mem_nhds ht₁),hr.eventually (lt_mem_nhds ht₂)]
        with n h₁ h₂
      exact (hs.seg n).graph_at ⟨le_of_lt h₁,le_of_lt h₂⟩
    obtain ⟨M,_,hb⟩ := hs.bounds h
    have hm : ∀ᶠ n in atTop, F n t ∈ Icc (-M) M := by
      filter_upwards [hb,hv] with n hn hv'
      exact abs_le.mp (hn.2 _ hv').1
    obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
    have hu := hφ.tendsto_atTop
    exact ⟨x,hausdorff_mem (hk.comp hu) (hx.prodMk_nhds (tendsto_const_nhds (x := t)))
      (hu.eventually hv)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz,ht⟩ := hausdorff_select hk hx
    have hv := (continuous_snd.tendsto (x,t)).comp ht
    exact ⟨le_of_tendsto_of_tendsto hl hv (.of_forall fun n =>
      (((hs.seg n).graph_iff.mp (hz n)).1).1),le_of_tendsto_of_tendsto hv hr
        (.of_forall fun n => (((hs.seg n).graph_iff.mp (hz n)).1).2)⟩

theorem SegmentSequence.limit_modulus (hs : SegmentSequence g p q P Q F)
    (h : BusemannEvent g) (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 A))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ A, ∀ v ∈ A, dist r.2 v.2 < δ → dist r.1 v.1 < ε := by
  obtain ⟨δ,hδ,hw⟩ := hs.modulus h (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro r hr v hv ht
  obtain ⟨X,hx,hX⟩ := hausdorff_select hk hr
  obtain ⟨Y,hy,hY⟩ := hausdorff_select hk hv
  have h₁ := ((continuous_fst.tendsto r).comp hX).dist ((continuous_fst.tendsto v).comp hY)
  have h₂ := ((continuous_snd.tendsto r).comp hX).dist ((continuous_snd.tendsto v).comp hY)
  refine lt_of_le_of_lt (le_of_tendsto h₁ ?_) (half_lt_self he)
  filter_upwards [hw,h₂.eventually (gt_mem_nhds ht)] with n hn ht'
  exact (hn _ (hx n) _ (hy n) ht').le

end StationaryHorizon
