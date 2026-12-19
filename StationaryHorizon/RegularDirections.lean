import StationaryHorizon.SignedBracket

open Filter Set MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d : ℝ}

theorem BusemannEvent.line (h : BusemannEvent g) (he : ¬ Exceptional (landscapeValue g) d)
    (s : ℝ) : IsLineLimit (landscapeValue g) s d
      (fun x => busemann (landscapeValue g) d .right (x,s) (0,s)) := by
  intro a ha
  obtain ⟨ε,hε,hu⟩ := h.bracket d (show 0 < a+|s| by positivity)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu] with u hw
  intro v hv x hx
  have h₁ : |x| ≤ a+|s| := (abs_le.mpr hx).trans (le_add_of_nonneg_right (abs_nonneg s))
  have h₂ : |(0:ℝ)| ≤ a+|s| := by rw [abs_zero]; positivity
  have h₃ : |s| ≤ a+|s| := by linarith
  have h₄ (p q : SpaceTimePoint) :
      busemann (landscapeValue g) d .left p q = busemann (landscapeValue g) d .right p q :=
    by_contra fun hn => he ⟨p,q,hn⟩
  rcases le_total 0 x with hpos | hneg
  · obtain ⟨hl,hr⟩ := hw v hv 0 x s h₂ h₁ h₃ hpos
    rw [h₄] at hl
    exact le_antisymm hr hl
  · obtain ⟨hl,hr⟩ := hw v hv x 0 s h₁ h₂ h₃ hneg
    rw [h₄] at hl
    have h₅ := h.add d .right (x,s) (0,s) (x,s)
    have h₆ := h.add d .right (x,s) (x,s) (x,s)
    linarith only [hl,hr,h₅,h₆]

theorem BusemannEvent.stable_iff (h : BusemannEvent g) :
    Stabilizes (landscapeValue g) d ↔ ¬ Exceptional (landscapeValue g) d := by
  constructor
  · rintro hs ⟨p,q,hne⟩
    exact hne ((h.eq_gap hs .left p q).trans (h.eq_gap hs .right p q).symm)
  · intro he
    exact h.regular.stabilizes h.flipped d fun k => ⟨_,h.line he k⟩

theorem nonexceptional_ae {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ¬ Exceptional (landscapeValue g) d := by
  filter_upwards [busemann_event hp,landscape_stabilizes hp d] with g h hs
  exact h.stable_iff.mp hs

variable {ι : Type*} {l : Filter ι} {u z : ι → ℝ}

theorem eventually_in_cone (hu : Tendsto u l atTop)
    (hz : Tendsto (fun i => z i / u i) l (𝓝 d)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, |z i / u i-d| ≤ ε ∧ u i * (z i / u i) = z i := by
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    hz.eventually (Metric.ball_mem_nhds d he)] with i hi hw
  rw [Real.dist_eq] at hw
  exact ⟨hw.le,mul_div_cancel₀ _ hi.ne'⟩

/-- Theorem 5.1(vi). Any filter of targets tending to infinity in a
nonexceptional direction gives eventual equality on the entire compact set. -/
theorem BusemannEvent.compact_limit (h : BusemannEvent g)
    (he : ¬ Exceptional (landscapeValue g) d) (σ : BusemannSide)
    {K : Set SpaceTimePoint} (hk : IsCompact K) (hu : Tendsto u l atTop)
    (hz : Tendsto (fun i => z i / u i) l (𝓝 d)) :
    ∀ᶠ i in l, ∀ p ∈ K, ∀ q ∈ K, landscapeValue g p.1 p.2 (z i) (u i) -
      landscapeValue g q.1 q.2 (z i) (u i) = busemann (landscapeValue g) d σ p q := by
  have hs := h.stable_iff.mpr he
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  have hb (p) (hp : p ∈ K) : inBox (|a|+1) p :=
    inBox_iff.mpr (by linarith [ha p hp,le_abs_self a])
  obtain ⟨ε,hε,hw⟩ := hs (|a|+1) (by positivity)
  filter_upwards [hu.eventually hw,eventually_in_cone hu hz hε] with i hi hv
  intro p hp q hq
  have hh := hi _ hv.1 p q (hb p hp) (hb q hq)
  unfold targetValue at hh
  rwa [hv.2,← h.eq_gap hs σ] at hh

end
end StationaryHorizon
