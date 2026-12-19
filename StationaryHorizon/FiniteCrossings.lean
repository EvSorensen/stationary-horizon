import StationaryHorizon.InteriorMeeting

open Set Filter
open scoped Topology

namespace StationaryHorizon

/-- At three fixed rational times only finitely many middle positions
are possible for paths confined to a specified box. -/
def FiniteCrossings (g : LandscapeField) : Prop :=
  ∀ a b c : ℚ, a < b → b < c → ∀ M : ℝ,
    {x : ℝ | ∃ f, GeodesicOn g f (Icc (a:ℝ) (c:ℝ)) ∧
      (∀ t ∈ Icc (a:ℝ) (c:ℝ), |f t| ≤ M) ∧ f b = x}.Finite

private theorem eventually_separated {K : Set ℝ} (hk : K.Finite)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ n → x = y := by
  refine (eventually_all_finite hk).mpr fun x _ => (eventually_all_finite hk).mpr fun y _ => ?_
  by_cases h : x = y
  · exact .of_forall fun _ _ => h
  filter_upwards [hd.eventually (gt_mem_nhds (dist_pos.mpr h))] with n hn
  exact fun he => False.elim (not_le.mpr hn he)

variable {g : LandscapeField} {p q : SpaceTimePoint} {P Q : ℕ → SpaceTimePoint}
    {F G : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

theorem FiniteCrossings.sequence (hc : FiniteCrossings g) (h : BusemannEvent g)
    (hs : SegmentSequence g p q P Q F) (hd : Tendsto δ atTop (𝓝 0))
    (hg : ∀ n, GeodesicOn g (G n) (Icc (P n).2 (Q n).2))
    (hw : ∀ n, ∀ t ∈ Icc (P n).2 (Q n).2, dist (G n t) (F n t) ≤ δ n) :
    ∀ᶠ n in atTop, ∃ t ∈ Icc (P n).2 (Q n).2, G n t = F n t := by
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hs.lt
  obtain ⟨a,ha,hab⟩ := exists_rat_btwn hb
  obtain ⟨c,hbc,hc'⟩ := exists_rat_btwn hb'
  obtain ⟨M,_,hm⟩ := hs.bounds h
  have hfin := hc a b c (by exact_mod_cast hab) (by exact_mod_cast hbc) (M+1)
  filter_upwards [hs.interior ha hc',hm,hd.eventually (gt_mem_nhds zero_lt_one),
    eventually_separated hfin hd] with n hn hm' he hsep
  have sub := Icc_subset_Icc hn.1 hn.2
  have hbt := sub (show (b:ℝ) ∈ Icc (a:ℝ) (c:ℝ) from ⟨hab.le,hbc.le⟩)
  have hF (t) (ht : t ∈ Icc (a:ℝ) (c:ℝ)) : |F n t| ≤ M :=
    (hm'.2 _ ((hs.seg n).graph_at (sub ht))).1
  have hG (t) (ht : t ∈ Icc (a:ℝ) (c:ℝ)) : |G n t| ≤ M+1 := by
    have hd' : |G n t - F n t| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (hw n t (sub ht)).trans (le_of_lt he)
    linarith only [abs_sub_abs_le_abs_sub (G n t) (F n t),hd',hF t ht]
  exact ⟨b,hbt,hsep _ ⟨G n,(hg n).mono sub,hG,rfl⟩
    _ ⟨F n,(hs.seg n).path.mono sub,fun t ht => (hF t ht).trans (lt_add_one _).le,rfl⟩
    (hw n b hbt)⟩

end StationaryHorizon
