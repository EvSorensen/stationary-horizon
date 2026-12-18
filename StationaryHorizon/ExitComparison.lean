import StationaryHorizon.Exit

open PathLaws.Queues

namespace StationaryHorizon

variable {B : ℕ → PinnedPath} {f g : PinnedPath} {a b : ℝ}
  (hb : ∀ i, has_left_slope (B i) 0)
  (hf : has_left_slope f a) (ha : 0 < a)
  (hg : has_left_slope g b) (hb' : 0 < b)

include hb hf ha hg hb'

/-- Evaluate the second boundary on a maximizing path for the first. -/
theorem height_compare (n : ℕ) (y : ℝ) :
    height B f n y + (g (rightExit B f n y) - f (rightExit B f n y)) ≤ height B g n y := by
  obtain ⟨w, hw, he⟩ := ((right_exit hb hf ha n).1 y).1
  have h := ((blpp_recursion hb hg hb' n).2 y).1.2
    ((score_iff B g n y _).mpr ⟨_, w, hw, rfl⟩)
  linarith only [h, he]

/-- Ordered boundary increments imply ordered rightmost exits. -/
theorem right_exit_compare (h : increment_le f g) (n : ℕ) (y : ℝ) :
    rightExit B f n y ≤ rightExit B g n y := by
  by_contra! hlt
  have hdiff := h _ _ hlt
  unfold increment at hdiff
  obtain ⟨w, hw, he⟩ := ((right_exit hb hf ha n).1 y).1
  apply hlt.not_ge
  refine ((right_exit hb hg hb' n).1 y).2 ⟨w, hw, ?_⟩
  linarith only [hdiff, he, height_compare hb hf ha hg hb' n y,
    height_compare hb hg hb' hf ha n y]

/-- In particular, two boundaries that agree on the half-line containing
both exits give identical passage values. -/
theorem height_eq_of_agree (n : ℕ) (y : ℝ)
    (h₁ : f (rightExit B f n y) = g (rightExit B f n y))
    (h₂ : f (rightExit B g n y) = g (rightExit B g n y)) :
    height B f n y = height B g n y := by
  linarith only [h₁, h₂, height_compare hb hf ha hg hb' n y,
    height_compare hb hg hb' hf ha n y]

end StationaryHorizon
