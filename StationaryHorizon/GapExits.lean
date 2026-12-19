import StationaryHorizon.GapRegularity

open Set Filter PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {d : ℝ}

theorem Stabilizes.dominates (h : Stabilizes L d) (hm : MetricComposition L)
    {p : SpaceTimePoint} {t : ℝ} (hp : p.2 < t) (q : SpaceTimePoint) (z : ℝ) :
    L p.1 p.2 z t + rayGap L d (z,t) q ≤ rayGap L d p q := by
  obtain ⟨u,h₁,h₂,hu⟩ :=
    ((h.pair p q).and ((h.pair (z,t) q).and (eventually_gt_atTop t))).exists
  rw [← h₁,← h₂]
  dsimp only [targetValue]
  linarith only [hm.triangle hp hu p.1 z (u*d)]

/-- A common compact set of candidate maximizers works throughout a
bounded interval of directions where the unsigned limits exist. -/
theorem RegularLandscape.gap_exits {g : LandscapeField} (h : RegularLandscape g)
    (hf : RegularLandscape (flipField g)) {p : SpaceTimePoint} {t D : ℝ}
    (hp : p.2 < t) (hD : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ ∀ d : ℝ, |d| ≤ D → Stabilizes (landscapeValue g) d →
      ∀ q : SpaceTimePoint, ∃ z : ℝ, |z| ≤ M ∧
        landscapeValue g p.1 p.2 z t + rayGap (landscapeValue g) d (z,t) q =
          rayGap (landscapeValue g) d p q := by
  obtain ⟨M,hM,hl⟩ := h.localizesAt hf ‖p‖ hp hD
  refine ⟨M,hM,?_⟩
  intro d hd hs q
  let a := M+|t|+‖q‖
  obtain ⟨ε,he,hu⟩ := hs a (by unfold a; positivity)
  unfold LocalizesAt at hl
  obtain ⟨u,hw,hloc,hpair,ht⟩ :=
    (hu.and (hl.and ((hs.pair p q).and (eventually_gt_atTop t)))).exists
  obtain ⟨z,hz⟩ := (h.metric p.1 (u*d) p.2 t u hp ht).1
  have hb : inBox ‖p‖ p := inBox_iff.mpr le_rfl
  have hZ := hloc p.1 p.2 d z hb.1 hb.2 le_rfl hd hz
  have hb' : inBox a (z,t) := by
    unfold inBox a
    dsimp
    constructor <;> linarith [abs_nonneg t,norm_nonneg q]
  have hq : inBox a q := inBox_iff.mpr (by unfold a; linarith [abs_nonneg t])
  refine ⟨z,hZ,?_⟩
  rw [← hpair,← hw d (by simpa using he.le) (z,t) q hb' hq]
  dsimp only at hz
  dsimp only [targetValue]
  linarith only [hz]

end
end StationaryHorizon
