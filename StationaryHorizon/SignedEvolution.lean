import StationaryHorizon.SignedRegularity

open Set PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {p q : SpaceTimePoint} {t : ℝ}

theorem BusemannEvent.dominates (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (hp : p.2 < t) (q : SpaceTimePoint) (z : ℝ) :
    landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) q ≤
      busemann (landscapeValue g) d σ p q := by
  let a := ‖p‖+‖q‖+‖(z,t)‖+1
  obtain ⟨r,_,hr⟩ := h.realize d σ (show 0 < a by unfold a; positivity) one_pos
  have h₁ : inBox a p := inBox_iff.mpr (by unfold a; linarith [norm_nonneg q,norm_nonneg (z,t)])
  have h₂ : inBox a q := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p,norm_nonneg (z,t)])
  have h₃ : inBox a (z,t) := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p,norm_nonneg q])
  rw [← hr _ _ h₃ h₂,← hr _ _ h₁ h₂]
  exact (h.stable r).dominates h.regular.metric hp q z

/-- Theorem 5.1(iv), with an arbitrary reference point and a maximum
attained on a bounded interval. -/
theorem BusemannEvent.backward (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (hp : p.2 < t) (q : SpaceTimePoint) :
    IsGreatest (range (fun z => landscapeValue g p.1 p.2 z t +
      busemann (landscapeValue g) d σ (z,t) q)) (busemann (landscapeValue g) d σ p q) := by
  constructor
  · obtain ⟨M,hM,hm⟩ := h.regular.gap_exits h.flipped hp (show 0 < |d|+1 by positivity)
    let a := ‖p‖+‖q‖+M+|t|
    obtain ⟨r,hr,hw⟩ := h.realize d σ (show 0 < a by unfold a; positivity) one_pos
    have hD : |(r : ℝ)| ≤ |d|+1 := by
      rw [abs_le]
      constructor <;> linarith [σ.bounds hr,le_abs_self d,neg_le_abs d]
    obtain ⟨z,hz,he⟩ := hm r hD (h.stable r) q
    have h₁ : inBox a p := inBox_iff.mpr (by unfold a; linarith [norm_nonneg q,abs_nonneg t])
    have h₂ : inBox a q := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p,abs_nonneg t])
    have h₃ : inBox a (z,t) := by
      unfold inBox a
      dsimp
      constructor <;> linarith [norm_nonneg p,norm_nonneg q,abs_nonneg t]
    refine ⟨z,?_⟩
    dsimp only
    rw [← hw _ _ h₃ h₂,← hw _ _ h₁ h₂]
    exact he
  · rintro _ ⟨z,rfl⟩
    exact h.dominates d σ hp q z

end
end StationaryHorizon
