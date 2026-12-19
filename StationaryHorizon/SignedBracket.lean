import StationaryHorizon.SignedRegularity

open Filter Set PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d a : ℝ}

def Exceptional (L : ℝ → ℝ → ℝ → ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ p q, busemann L d .left p q ≠ busemann L d .right p q

theorem BusemannEvent.eq_gap (h : BusemannEvent g) (hs : Stabilizes (landscapeValue g) d)
    (σ : BusemannSide) (p q : SpaceTimePoint) :
    busemann (landscapeValue g) d σ p q = rayGap (landscapeValue g) d p q := by
  let a := ‖p‖+‖q‖+1
  have ha : 0 < a := by unfold a; positivity
  have hp : inBox a p := inBox_iff.mpr (by unfold a; linarith [norm_nonneg q])
  have hq : inBox a q := inBox_iff.mpr (by unfold a; linarith [norm_nonneg p])
  obtain ⟨ε,he,hu⟩ := hs a ha
  obtain ⟨r,hr,hw⟩ := h.realize d σ ha he
  have hv : |(r : ℝ)-d| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith [σ.bounds hr]
  obtain ⟨u,h₁,h₂⟩ := (hu.and ((h.stable r).pair p q)).exists
  exact (hw p q hp hq).symm.trans (h₂.symm.trans (h₁ r hv p q hp hq))

/-- The two signed values trap all nearby horizontal differences on a
whole box, with no exclusion of random exceptional directions. -/
theorem BusemannEvent.bracket (h : BusemannEvent g) (d : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, |v-d| ≤ ε →
      ∀ x y s : ℝ, |x| ≤ a → |y| ≤ a → |s| ≤ a → x ≤ y →
        busemann (landscapeValue g) d .left (y,s) (x,s) ≤
          landscapeValue g y s (u*v) u - landscapeValue g x s (u*v) u ∧
        landscapeValue g y s (u*v) u - landscapeValue g x s (u*v) u ≤
          busemann (landscapeValue g) d .right (y,s) (x,s) := by
  obtain ⟨r,hr,hr'⟩ := h.realize d .left ha one_pos
  obtain ⟨t,ht,ht'⟩ := h.realize d .right ha one_pos
  have hrd : (r : ℝ) < d := hr.2
  have hdt : d < (t : ℝ) := ht.1
  obtain ⟨ε,he,hu⟩ := h.stable r a ha
  obtain ⟨δ,hδ,hw⟩ := h.stable t a ha
  refine ⟨_,lt_min (sub_pos.mpr hrd) (sub_pos.mpr hdt),?_⟩
  filter_upwards [hu,hw,eventually_gt_atTop a] with u h₁ h₂ hU
  intro v hv x y s hx hy hs hxy
  have h₃ : (r : ℝ) ≤ v := by linarith only [(abs_le.mp (le_min_iff.mp hv).1).1]
  have h₄ : v ≤ (t : ℝ) := by linarith only [(abs_le.mp (le_min_iff.mp hv).2).2]
  have hsu := ((le_abs_self _).trans hs).trans_lt hU
  have hpu := ha.trans hU
  have h₅ := (h₁ r (by simpa using he.le) (y,s) (x,s) ⟨hy,hs⟩ ⟨hx,hs⟩).trans
    (hr' _ _ ⟨hy,hs⟩ ⟨hx,hs⟩)
  have h₆ := (h₂ t (by simpa using hδ.le) (y,s) (x,s) ⟨hy,hs⟩ ⟨hx,hs⟩).trans
    (ht' _ _ ⟨hy,hs⟩ ⟨hx,hs⟩)
  rw [← h₅,← h₆]
  dsimp only [targetValue]
  constructor
  · linarith only [h.regular.ordered s u hsu x y _ _ hxy (mul_le_mul_of_nonneg_left h₃ hpu.le)]
  · linarith only [h.regular.ordered s u hsu x y _ _ hxy (mul_le_mul_of_nonneg_left h₄ hpu.le)]

end
end StationaryHorizon
