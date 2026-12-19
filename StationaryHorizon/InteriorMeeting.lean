import StationaryHorizon.GraphDistance
import StationaryHorizon.SegmentSequence

open Set Filter Metric
open scoped Topology

namespace StationaryHorizon

/-- The close-geodesic meeting property in Lemma B.10, expressed for
compact subsets of the open set of time-ordered endpoint pairs. -/
def MeetingBound (g : LandscapeField) : Prop :=
  ∀ K : Set (SpaceTimePoint × SpaceTimePoint), IsCompact K →
    (∀ z ∈ K, z.1.2 < z.2.2) → ∃ ε : ℝ, 0 < ε ∧
    ∀ {a b : ℝ} {f k : ℝ → ℝ}, a < b →
      ((f a,a),(f b,b)) ∈ K → ((k a,a),(k b,b)) ∈ K →
      GeodesicOn g f (Icc a b) → GeodesicOn g k (Icc a b) →
      (∀ t ∈ Icc a b, dist (k t) (f t) ≤ ε) → ∃ t ∈ Icc a b, k t = f t

variable {g : LandscapeField} {p q : SpaceTimePoint} {f : ℝ → ℝ} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ} {a b : ℝ}

theorem SegmentSequence.interior (hs : SegmentSequence g p q P Q F)
    (ha : p.2 < a) (hb : b < q.2) :
    ∀ᶠ n in atTop, (P n).2 ≤ a ∧ b ≤ (Q n).2 := by
  have hl := (continuous_snd.tendsto p).comp hs.left
  have hr := (continuous_snd.tendsto q).comp hs.right
  filter_upwards [hl.eventually (gt_mem_nhds ha),hr.eventually (lt_mem_nhds hb)] with n hn hm
  exact ⟨le_of_lt hn,le_of_lt hm⟩

/-- Every fixed subinterval of positive length in the interior eventually
contains a meeting. Neither segment needs to be unique here. -/
theorem SegmentSequence.meeting (hs : SegmentSequence g p q P Q F) (hm : MeetingBound g)
    (hf : Segment g p q f) (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 hf.graph))
    (ha : p.2 < a) (hab : a < b) (hb : b < q.2) :
    ∀ᶠ n in atTop, ∃ t ∈ Icc a b, F n t = f t := by
  let J := fun t => closedBall (f t) 1 ×ˢ ({t} : Set ℝ)
  have hc (t) : IsCompact (J t) := (isCompact_closedBall _ _).prod isCompact_singleton
  have hu : ∀ z ∈ J a ×ˢ J b, z.1.2 < z.2.2 := by
    intro z hz
    have h₁ : z.1.2 = a := hz.1.2
    have h₂ : z.2.2 = b := hz.2.2
    rwa [h₁,h₂]
  obtain ⟨ε,he,hw⟩ := hm _ ((hc a).prod (hc b)) hu
  obtain ⟨δ,hd,hδ⟩ := hf.uniform_graph (lt_min zero_lt_one he)
  have sub := Icc_subset_Icc ha.le hb.le
  filter_upwards [hs.interior ha hb,(Metric.tendsto_nhds.mp hk) δ hd] with n hn hv
  have sub' := Icc_subset_Icc hn.1 hn.2
  have h₁ (t) (ht : t ∈ Icc a b) := hδ (hs.seg n) hv t (sub' ht) (sub ht)
  have h₂ (t) (ht : t ∈ Icc a b) : (F n t,t) ∈ J t :=
    ⟨mem_closedBall.mpr (lt_min_iff.mp (h₁ t ht)).1.le,rfl⟩
  exact hw (f := f) (k := F n) hab
    ⟨⟨mem_closedBall_self zero_le_one,rfl⟩,⟨mem_closedBall_self zero_le_one,rfl⟩⟩
    ⟨h₂ _ (left_mem_Icc.mpr hab.le),h₂ _ (right_mem_Icc.mpr hab.le)⟩
    (hf.path.mono sub) ((hs.seg n).path.mono sub')
    (fun t ht => (lt_min_iff.mp (h₁ t ht)).2.le)

end StationaryHorizon
