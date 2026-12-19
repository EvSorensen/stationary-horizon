import StationaryHorizon.Rejoin

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {f k : ℝ → ℝ}
    {d : ℝ} {σ : BusemannSide}

/-- Theorem 7.1(ii). Two different calibrated paths from a common
point disagree on exactly one bounded open interval. -/
theorem OrderedEvent.split_interval (h : OrderedEvent g)
    (hf : CalibratedRay g d σ p f) (hk : CalibratedRay g d σ p k)
    (hne : ∃ t > p.2, f t ≠ k t) :
    ∃ a b : ℝ, p.2 ≤ a ∧ a < b ∧ {t | p.2 < t ∧ f t ≠ k t} = Ioo a b := by
  let A := {t | p.2 < t ∧ f t ≠ k t}
  obtain ⟨T,_,_,he⟩ := h.coalescence hf hk
  have hu : BddAbove A := ⟨T,fun t ht => le_of_not_ge fun hw => ht.2 (he hw)⟩
  have hl : BddBelow A := ⟨p.2,fun t ht => ht.1.le⟩
  have hn : A.Nonempty := by
    obtain ⟨t,ht,hneq⟩ := hne
    exact ⟨t,ht,hneq⟩
  have hi : A ⊆ Ioo (sInf A) (sSup A) := by
    intro t ht
    have hc := (hf.continuous h.toBusemannEvent).continuousAt (Ici_mem_nhds ht.1)
    have hd := (hk.continuous h.toBusemannEvent).continuousAt (Ici_mem_nhds ht.1)
    have hm : ∀ᶠ u in 𝓝 t, f u ≠ k u := by
      rcases ht.2.lt_or_gt with hv|hv
      · exact (hc.eventually_lt hd hv).mono fun _ hw => hw.ne
      exact (hd.eventually_lt hc hv).mono fun _ hw => hw.ne'
    have ho : A ∈ 𝓝 t := (eventually_gt_nhds ht.1).and hm
    obtain ⟨l,r,⟨hlt,htr⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
    obtain ⟨x,hx,hxt⟩ := exists_between hlt
    obtain ⟨y,hty,hy⟩ := exists_between htr
    exact ⟨(csInf_le hl (hw ⟨hx,hxt.trans htr⟩)).trans_lt hxt,
      hty.trans_le (le_csSup hu (hw ⟨hlt.trans hty,hy⟩))⟩
  have hp := le_csInf hn (show ∀ x ∈ A, p.2 ≤ x from fun _ hx => hx.1.le)
  refine ⟨sInf A,sSup A,hp,nonempty_Ioo.mp (hn.mono hi),Subset.antisymm hi ?_⟩
  intro t ht
  obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt hn ht.1
  obtain ⟨y,hy,hty⟩ := exists_lt_of_lt_csSup hn ht.2
  exact ⟨hp.trans_lt ht.1,fun het => hy.2 (h.rejoin hf hk hx.1.le hx.1.le hx.2 hxt het hty.le)⟩

end StationaryHorizon
