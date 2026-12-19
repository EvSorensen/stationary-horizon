import StationaryHorizon.GraphDomain

open Filter Set TopologicalSpace
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {P Q : ℕ → SpaceTimePoint}
    {F : ℕ → ℝ → ℝ} {A : NonemptyCompacts SpaceTimePoint}

set_option maxHeartbeats 850000 in
theorem SegmentSequence.triples (hs : SegmentSequence g p q P Q F)
    (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 A))
    {a b c : SpaceTimePoint} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a.2 < b.2) (hbc : b.2 < c.2) :
    travel g a b + travel g b c = travel g a c := by
  obtain ⟨X,hx,hX⟩ := hausdorff_select hk ha
  obtain ⟨Y,hy,hY⟩ := hausdorff_select hk hb
  obtain ⟨Z,hz,hZ⟩ := hausdorff_select hk hc
  have h₁ := (travel_continuousAt g hab).tendsto.comp (hX.prodMk_nhds hY)
  have h₂ := (travel_continuousAt g hbc).tendsto.comp (hY.prodMk_nhds hZ)
  have h₃ := (travel_continuousAt g (hab.trans hbc)).tendsto.comp (hX.prodMk_nhds hZ)
  have ht := (continuous_snd.tendsto a).comp hX
  have hu := (continuous_snd.tendsto b).comp hY
  have hv := (continuous_snd.tendsto c).comp hZ
  apply tendsto_nhds_unique_of_eventuallyEq (h₁.add h₂) h₃
  filter_upwards [ht.eventually_lt hu hab,hu.eventually_lt hv hbc] with n hxy hyz
  obtain ⟨hx',ex⟩ := (hs.seg n).graph_iff.mp (hx n)
  obtain ⟨hy',ey⟩ := (hs.seg n).graph_iff.mp (hy n)
  obtain ⟨hz',ez⟩ := (hs.seg n).graph_iff.mp (hz n)
  have he := (hs.seg n).path.2 hx' hy' hz' hxy hyz
  simp only [leg,ex,ey,ez] at he
  exact he

/-- Lemma B.11. A Hausdorff limit of geodesic graphs with converging
endpoints is the graph of a geodesic with the prescribed endpoints. -/
theorem SegmentSequence.graph_limit (hs : SegmentSequence g p q P Q F) (h : BusemannEvent g)
    (hk : Tendsto (fun n => (hs.seg n).graph) atTop (𝓝 A)) :
    ∃ f, ∃ hf : Segment g p q f, hf.graph = A := by
  obtain ⟨hp,hq,ht⟩ := hs.times h hk
  have hex (t : ℝ) : ∃ x : ℝ, t ∈ Icc p.2 q.2 → (x,t) ∈ A := by
    by_cases ha : t ∈ Icc p.2 q.2
    · obtain ⟨x,hx⟩ := (ht t).mp ha
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun hh => (ha hh).elim⟩
  choose f hf using hex
  have hu (r : SpaceTimePoint) (hr : r ∈ A) : f r.2 = r.1 := by
    have ha := (ht r.2).mpr ⟨r.1,hr⟩
    by_contra hne
    have hd := dist_pos.mpr hne
    obtain ⟨δ,hδ,hw⟩ := hs.limit_modulus h hk hd
    exact (lt_irrefl _) (hw (f r.2,r.2) (hf _ ha) r hr (by simpa using hδ))
  have hc : ContinuousOn f (Icc p.2 q.2) := by
    intro t ht'
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,hw⟩ := hs.limit_modulus h hk he
    exact ⟨δ,hδ,fun u hu hut => hw _ (hf u hu) _ (hf t ht') hut⟩
  have hg : Segment g p q f := by
    refine ⟨hs.lt,hu p hp,hu q hq,hc,?_⟩
    intro s t u hs' ht' hu' hst htu
    exact hs.triples hk (hf s hs') (hf t ht') (hf u hu') hst htu
  refine ⟨f,hg,?_⟩
  apply SetLike.ext
  intro r
  rw [hg.graph_iff]
  constructor
  · rintro ⟨hr,he⟩
    have hw := hf _ hr
    rwa [he,Prod.eta] at hw
  · intro hr
    exact ⟨(ht r.2).mpr ⟨r.1,hr⟩,hu r hr⟩

end StationaryHorizon
