import StationaryHorizon.WindowBarrier

open Filter

namespace StationaryHorizon

noncomputable section

abbrev PassageField := ℝ → ℝ → ℝ → ℝ → ℝ

/-- Only rectangles separated from the time diagonal are used.
The approximating fields need not be continuous. -/
def RectangleConvergence (F : ℕ → PassageField) (L : PassageField) : Prop :=
  ∀ R a b c d : ℝ, 0 ≤ R → a ≤ b → b < c → c ≤ d → ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop, ∀ x s y t : ℝ, |x| ≤ R → |y| ≤ R → a ≤ s → s ≤ b → c ≤ t → t ≤ d →
      |F n x s y t - L x s y t| ≤ η

/-- An excursion through (z,r) forces the two longer comparison legs
to dominate the path extended by vertical segments at both ends. -/
def ExcursionWitness (F : PassageField) (c x s y t : ℝ) : Prop :=
  let d := t-s
  ∃ z r : ℝ, 3/8 ≤ |z-c| ∧ |z-c| ≤ 1/2 ∧ s-d/32 ≤ r ∧ r ≤ t+d/32 ∧
    F x (s-d/16) x s + F x s y t + F y t y (t+d/16) ≤
      F x (s-d/16) z r + F z r y (t+d/16)

variable {F : ℕ → PassageField} {L : PassageField} {c ε x s y t : ℝ}

theorem RectangleConvergence.point (h : RectangleConvergence F L)
    (x y : ℝ) (ht : s < t) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, |F n x s y t - L x s y t| ≤ η := by
  filter_upwards [h (|x|+|y|) s s t t (by positivity) le_rfl ht le_rfl η he] with n hn
  exact hn x s y t (by linarith [abs_nonneg y]) (by linarith [abs_nonneg x])
    le_rfl le_rfl le_rfl le_rfl

/-- Pathwise transfer of the barrier to a fixed pair of endpoints.
No convergence of parameterized geodesics is needed for this step. -/
theorem WindowBarrier.eventually_no_excursion (h : WindowBarrier L c ε)
    (hf : RectangleConvergence F L) (hx : |x-c| ≤ 1/4) (hy : |y-c| ≤ 1/4)
    (hs : 0 ≤ s) (ht : s < t) (he : t ≤ ε) :
    ∀ᶠ n in atTop, ¬ ExcursionWitness (F n) c x s y t := by
  let d := t-s
  let R := |c|+1
  have hd : 0 < d := sub_pos.mpr ht
  have hp : 0 < 1/(80*d) := by positivity
  have hη := div_pos hp (show (0:ℝ) < 6 by norm_num)
  have hR : 0 ≤ R := by unfold R; positivity
  have hab : s-d/32 ≤ t+d/32 := by linarith
  have hw (z : ℝ) (hz : |z-c| ≤ 1/2) : |z| ≤ R := by
    have hh := abs_add_le (z-c) c
    rw [sub_add_cancel] at hh
    unfold R
    linarith
  filter_upwards [hf.point x x (show s-d/16 < s by linarith) hη,
    hf.point x y ht hη,hf.point y y (show t < t+d/16 by linarith) hη,
    hf R (s-d/16) (s-d/16) (s-d/32) (t+d/32) hR le_rfl (by linarith) hab _ hη,
    hf R (s-d/32) (t+d/32) (t+d/16) (t+d/16) hR hab (by linarith) le_rfl _ hη]
    with n h₁ h₂ h₃ hl hr
  rintro ⟨z,r,hz,hZ,hu,hv,hh⟩
  have h₄ := hl x _ z r (hw x (by linarith)) (hw z hZ) le_rfl le_rfl hu hv
  have h₅ := hr z r y _ (hw z hZ) (hw y (by linarith)) hu hv le_rfl le_rfl
  have hb := h x s y t hx hy hs ht he z r hz hZ hu hv
  linarith only [hp,hb,hh,(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1,
    (abs_le.mp h₄).2,(abs_le.mp h₅).2]

end
end StationaryHorizon
