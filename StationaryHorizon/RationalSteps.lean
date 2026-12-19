import StationaryHorizon.Busemann

open Set Filter MeasureTheory PathLaws.DL.Draft PathLaws.Cadlag PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField}

def CutProfiles (g : LandscapeField) (n : ℝ) : Prop :=
  ∃ G : ℝ → PinnedPath, (∀ r : ℚ, IsLineLimit (landscapeValue g) n r (G r)) ∧
    ∀ d : ℝ, ∀ σ : BusemannSide, ∀ K : Set ℝ, IsCompact K →
      ∃ ε : ℝ, 0 < ε ∧ ∃ f : ℝ → ℝ, ∀ r ∈ σ.interval d ε, EqOn (G r).val f K

theorem cut_profiles {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (n : ℝ) : ∀ᵐ g ∂P.toMeasure, CutProfiles g n := by
  obtain ⟨G,hm,hc,hH,hr⟩ := ray_horizon_at hp n
  filter_upwards [ae_all_iff.mpr (fun r : ℚ => hr r),hH.all_window_steps hm hc] with g hg hs
  refine ⟨G g,hg,?_⟩
  intro d σ K hK
  obtain ⟨ε,he,hl,hr'⟩ := hs d K hK
  refine ⟨ε,he,?_⟩
  cases σ with
  | left => exact ⟨leftProfile (G g) d,fun r hr _ hx => hl r hr _ hx⟩
  | right => exact ⟨(G g d).val,fun r hr _ hx => hr' r hr _ hx⟩

theorem RegularLandscape.rationalSteps (h : RegularLandscape g)
    (hf : RegularLandscape (flipField g)) (hc : ∀ k : ℕ, CutProfiles g k) :
    RationalSteps (landscapeValue g) := by
  intro a d σ _
  obtain ⟨k,hk⟩ := exists_nat_gt a
  obtain ⟨G,hG,hs⟩ := hc k
  obtain ⟨M,hM,hl⟩ := h.localizesAt hf a hk (show 0 < |d|+1 by positivity)
  obtain ⟨ε,he,f,hw⟩ := hs d σ (Icc (-M) M) isCompact_Icc
  have he' := lt_min he one_pos
  have ha (r : ℚ) (hr : (r : ℝ) ∈ σ.interval d (min ε 1))
      (p q : SpaceTimePoint) (hp : inBox a p) (hq : inBox a q) :
      rayGap (landscapeValue g) r p q =
        pullFrom (landscapeValue g) k M f p - pullFrom (landscapeValue g) k M f q := by
    have hb := σ.bounds hr
    have hd : |(r : ℝ)| < |d|+1 := by
      rw [abs_lt]
      constructor <;> linarith [min_le_right ε (1:ℝ),le_abs_self d,neg_le_abs d]
    rw [hl.gap_formula h.metric hk hM hd (hG r) hp hq
      ((le_abs_self _).trans hp.2) ((le_abs_self _).trans hq.2),
      pullFrom_congr (hw r (σ.mono (min_le_left ε 1) hr))]
  refine ⟨_,he',fun r hr p q hp hq => ?_⟩
  exact (ha r hr p q hp hq).trans (busemann_eq he' (fun u hu => ha u hu p q hp hq)).symm

/-- A single event for countably many exact ray limits and the local
step property at every real direction on every bounded box. -/
structure BusemannEvent (g : LandscapeField) : Prop where
  regular : RegularLandscape g
  flipped : RegularLandscape (flipField g)
  stable : ∀ r : ℚ, Stabilizes (landscapeValue g) r
  steps : RationalSteps (landscapeValue g)

theorem busemann_event {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, BusemannEvent g := by
  filter_upwards [landscape_regular hp,(flip_preserving hp).quasiMeasurePreserving.ae
    (landscape_regular hp),ae_all_iff.mpr (fun k : ℕ => cut_profiles hp k),
    ae_all_iff.mpr (fun r : ℚ => landscape_stabilizes hp r)] with g h hf hc hs
  exact ⟨h,hf,hs,h.rationalSteps hf hc⟩

end
end StationaryHorizon
