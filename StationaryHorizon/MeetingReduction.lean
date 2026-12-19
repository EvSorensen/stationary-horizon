import StationaryHorizon.FiniteCrossings

open Set Filter
open scoped Topology

namespace StationaryHorizon

/-- Reduction of B.10 to three rational times. The compactness of the
endpoint pairs leaves room for a fixed rational time interval after
passing to a subsequence. Only one of the two sequences needs a bound. -/
theorem FiniteCrossings.meeting_bound {g : LandscapeField} (hc : FiniteCrossings g)
    (h : BusemannEvent g) : MeetingBound g := by
  intro K hk ht
  by_contra hn
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ (a b : ℝ) (f k : ℝ → ℝ), a < b ∧
      ((f a,a),(f b,b)) ∈ K ∧ GeodesicOn g f (Icc a b) ∧ GeodesicOn g k (Icc a b) ∧
      (∀ t ∈ Icc a b, dist (k t) (f t) ≤ δ n) ∧ ¬ ∃ t ∈ Icc a b, k t = f t := by
    by_contra hf
    apply hn
    refine ⟨δ n,by unfold δ; positivity,?_⟩
    intro a b f k hab hp _ h₁ h₂ hw
    exact by_contra fun he => hf ⟨a,b,f,k,hab,hp,h₁,h₂,hw,he⟩
  choose a b F G hab hp hF hG hw he using hex
  let P := fun n => (F n (a n),a n)
  let Q := fun n => (F n (b n),b n)
  obtain ⟨z,hz,φ,hφ,hk'⟩ := hk.tendsto_subseq (x := fun n => (P n,Q n)) hp
  have hs : SegmentSequence g z.1 z.2 (P ∘ φ) (Q ∘ φ) (F ∘ φ) :=
    ⟨ht z hz,(continuous_fst.tendsto z).comp hk',
      (continuous_snd.tendsto z).comp hk',fun n => ⟨hab (φ n),rfl,rfl,hF (φ n)⟩⟩
  obtain ⟨n,hn⟩ := (hc.sequence h hs (hd.comp hφ.tendsto_atTop)
    (G := G ∘ φ) (fun n => hG (φ n)) (fun n => hw (φ n))).exists
  exact he (φ n) hn

end StationaryHorizon
