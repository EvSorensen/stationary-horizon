import StationaryHorizon.BoundedExtension

open Set Filter PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {g : LandscapeField} {a b n D M : ℝ}

/-- Uniform localization at the cut n, for a bounded box of starting
points separated from the cut and a bounded interval of speeds. -/
def LocalizesAt (L : ℝ → ℝ → ℝ → ℝ → ℝ) (a b n D M : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∀ x s v z : ℝ, |x| ≤ a → |s| ≤ a → s ≤ b → |v| ≤ D →
    L x s z n + L z n (u*v) u = L x s (u*v) u → |z| ≤ M

theorem RegularLandscape.localizesAt (h : RegularLandscape g)
    (hf : RegularLandscape (flipField g)) (a : ℝ) (hb : b < n) (hD : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ LocalizesAt (landscapeValue g) a b n D M := by
  obtain ⟨_,hc⟩ := h.bound
  obtain ⟨T,he,hT,ht⟩ := ((hc.bounded_extension h.metric a hD).and
    ((eventually_gt_atTop (n+a+1)).and (eventually_gt_atTop 0))).exists
  have hd : 0 < min (n-b) 1 := lt_min (sub_pos.mpr hb) one_pos
  have hU : 0 < T+|n|+|a| := by positivity
  obtain ⟨M,hM,hm⟩ := h.middle_bound hf hd hU n (a+T*(4*D+1))
  refine ⟨M,hM,?_⟩
  unfold LocalizesAt
  filter_upwards [he] with u hu
  intro x s v z hx hs hs' hv hz
  have hs₀ := (abs_le.mp hs).1
  have h₁ := (abs_le.mp hs).2
  obtain ⟨y,hy,hy'⟩ := hu x s n z v hx hs hv (hs'.trans_lt hb) (by linarith) hz
  apply hm x s y (s+T) z (hx.trans (le_add_of_nonneg_right (by positivity))) hy _ _ _ _ hy'
  · exact (min_le_left _ _).trans (by linarith)
  · linarith [le_abs_self n,le_abs_self a]
  · exact (min_le_right _ _).trans (by linarith)
  · linarith [neg_le_abs n,le_abs_self a]

end
end StationaryHorizon
