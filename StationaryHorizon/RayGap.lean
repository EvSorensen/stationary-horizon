import StationaryHorizon.PullFrom

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {a b n D M d : ℝ} {f : ℝ → ℝ}

/-- A measurable choice on every field. On the event used below the
sequence is eventually constant for each pair, locally uniformly. -/
def rayGap (L : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ) (p q : SpaceTimePoint) : ℝ :=
  limsup (fun k : ℕ => targetValue L k d p - targetValue L k d q) atTop

theorem measurable_targetValue (u d : ℝ) (p : SpaceTimePoint) :
    Measurable (fun g => targetValue (landscapeValue g) u d p) := by
  unfold targetValue landscapeValue
  split
  · exact ContinuousMap.measurable_eval _
  · exact measurable_const

theorem measurable_rayGap (d : ℝ) (p q : SpaceTimePoint) :
    Measurable (fun g => rayGap (landscapeValue g) d p q) :=
  Measurable.limsup (fun k =>
    (measurable_targetValue k d p).sub (measurable_targetValue k d q))

theorem rayGap_eq {p q : SpaceTimePoint} {z : ℝ}
    (h : ∀ᶠ u : ℝ in atTop, targetValue L u d p - targetValue L u d q = z) :
    rayGap L d p q = z := by
  have ht : Tendsto (fun u : ℝ => targetValue L u d p - targetValue L u d q) atTop (𝓝 z) :=
    tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm)
  exact (ht.comp tendsto_natCast_atTop_atTop).limsup_eq

theorem LocalizesAt.gap_formula (hl : LocalizesAt L a b n D M) (hm : MetricComposition L)
    (hb : b < n) (hM : 0 < M) (hd : |d| < D) (hf : IsLineLimit L n d f)
    {p q : SpaceTimePoint} (hp : inBox a p) (hq : inBox a q) (hs : p.2 ≤ b) (ht : q.2 ≤ b) :
    rayGap L d p q = pullFrom L n M f p - pullFrom L n M f q := by
  obtain ⟨ε,he,hu⟩ := hl.pull hm hb hM hd hf
  apply rayGap_eq
  filter_upwards [hu] with u hw
  have ht' := hw d (by simpa using he.le)
  rw [← ht' p hp hs,← ht' q hq ht]
  ring

def Stabilizes (L : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, |v-d| ≤ ε →
    ∀ p q : SpaceTimePoint, inBox a p → inBox a q →
      targetValue L u v p - targetValue L u v q = rayGap L d p q

theorem RegularLandscape.stabilizes {g : LandscapeField} (h : RegularLandscape g)
    (hf : RegularLandscape (flipField g)) (d : ℝ)
    (he : ∀ k : ℕ, ∃ f, IsLineLimit (landscapeValue g) k d f) :
    Stabilizes (landscapeValue g) d := by
  intro a _
  obtain ⟨k,hk⟩ := exists_nat_gt a
  obtain ⟨M,hM,hl⟩ := h.localizesAt hf a hk (show 0 < |d|+1 by positivity)
  obtain ⟨f,he'⟩ := he k
  have hd : |d| < |d|+1 := lt_add_one _
  obtain ⟨ε,hε,hu⟩ := hl.pull h.metric hk hM hd he'
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu] with u hw
  intro v hv p q hp hq
  have hs := (le_abs_self _).trans hp.2
  have ht := (le_abs_self _).trans hq.2
  rw [hl.gap_formula h.metric hk hM hd he' hp hq hs ht,
    ← hw v hv p hp hs,← hw v hv q hq ht]
  ring

/-- For each fixed direction one event works for all pairs of space-time
points, with exact stabilization uniform on bounded sets. -/
theorem landscape_stabilizes {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, Stabilizes (landscapeValue g) d := by
  have he (k : ℕ) : ∀ᵐ g ∂P.toMeasure, ∃ f, IsLineLimit (landscapeValue g) k d f := by
    obtain ⟨G,_,_,_,hr⟩ := ray_horizon_at hp k
    exact (hr d).mono fun _ hw => ⟨_,hw⟩
  filter_upwards [landscape_regular hp,(flip_preserving hp).quasiMeasurePreserving.ae
    (landscape_regular hp),ae_all_iff.mpr he] with g hg hf hw
  exact hg.stabilizes hf d hw

end
end StationaryHorizon
