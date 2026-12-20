module

public import StationaryHorizon.Exit

@[expose] public section

open Set PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {B : ℕ → PinnedPath} {n : ℕ} {z t x y u v : ℝ}

/-- Exchange tails at a crossing. The combined weight is unchanged. -/
theorem path_crossing (hzt : z ≤ t) (hxy : x ≤ y)
    (hu : pathWeight B z n y u) (hv : pathWeight B t n x v) :
    ∃ r s, pathWeight B z n x r ∧ pathWeight B t n y s ∧ r + s = u + v := by
  induction n generalizing x y u v with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨0, 0, ⟨le_antisymm hzt hxy, rfl⟩, ⟨le_antisymm hxy hzt, rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, a, ha, rfl⟩ := hu
    obtain ⟨q, hq, b, hb, rfl⟩ := hv
    rcases le_total p q with h | h
    · refine ⟨_, _, ⟨p, h.trans hq, a, ha, rfl⟩, ⟨q, hq.trans hxy, b, hb, rfl⟩, ?_⟩
      unfold increment
      ring
    · obtain ⟨r, s, hr, hs, he⟩ := ih h ha hb
      refine ⟨_, _, ⟨q, hq, r, hr, rfl⟩, ⟨p, hp, s, hs, rfl⟩, ?_⟩
      linarith only [he]

theorem path_exists (B : ℕ → PinnedPath) (n : ℕ) (h : z ≤ y) :
    ∃ w, pathWeight B z (n+1) y w := by
  induction n with
  | zero => exact ⟨_, z, h, 0, ⟨rfl, rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, y, le_rfl, w, hw, rfl⟩

theorem path_order (h : pathWeight B z n y u) : z ≤ y := by
  induction n generalizing y u with
  | zero => exact h.1.le
  | succ n ih =>
    obtain ⟨x, hx, v, hv, _⟩ := h
    exact (ih hv).trans hx

/-- Point-to-point value for n horizontal segments, starting at z. -/
def passage (B : ℕ → PinnedPath) (n : ℕ) (z y : ℝ) :=
  sSup {w | pathWeight B z n y w}

variable {f : PinnedPath} {a : ℝ} (hb : ∀ i, has_left_slope (B i) 0)
  (hf : has_left_slope f a) (ha : 0 < a)
include hb hf ha

theorem weight_le_height (h : pathWeight B z n y u) :
    f z + u ≤ height B f n y :=
  ((blpp_recursion hb hf ha n).2 y).1.2 ((score_iff B f n y _).mpr ⟨z, u, h, rfl⟩)

theorem weight_le_passage (h : pathWeight B z n y u) : u ≤ passage B n z y :=
  le_csSup ⟨height B f n y - f z, fun _ hw =>
    le_sub_iff_add_le'.mpr (weight_le_height hb hf ha hw)⟩ h

/-- The rightmost exit realizes the variational formula in point-to-point notation. -/
theorem passage_variational (n : ℕ) (y : ℝ) :
    rightExit B f (n+1) y ≤ y ∧
    height B f (n+1) y = f (rightExit B f (n+1) y) +
      passage B (n+1) (rightExit B f (n+1) y) y ∧
    ∀ z ≤ y, f z + passage B (n+1) z y ≤ height B f (n+1) y := by
  have h (z : ℝ) (hz : z ≤ y) : f z + passage B (n+1) z y ≤ height B f (n+1) y := by
    apply le_sub_iff_add_le'.mp
    exact csSup_le (path_exists B n hz) fun _ hw =>
      le_sub_iff_add_le'.mpr (weight_le_height hb hf ha hw)
  obtain ⟨v, hv, hv'⟩ := ((right_exit hb hf ha (n+1)).1 y).1
  refine ⟨path_order hv, le_antisymm ?_ (h _ (path_order hv)), h⟩
  linarith only [hv', weight_le_passage hb hf ha hv]

/-- A right exit at x forces a large forward increment. -/
theorem exit_right_bound (hz : z ≤ x) (hxy : x ≤ y)
    (he : z ≤ rightExit B f (n+1) x) :
    passage B (n+1) z y - passage B (n+1) z x ≤
      height B f (n+1) y - height B f (n+1) x := by
  obtain ⟨v, hv, hv'⟩ := ((right_exit hb hf ha (n+1)).1 x).1
  apply sub_le_iff_le_add.mpr
  refine csSup_le (path_exists B n (hz.trans hxy)) ?_
  intro u hu
  obtain ⟨r, s, hr, hs, hrs⟩ := path_crossing he hxy hu hv
  linarith only [hrs, hv', weight_le_passage hb hf ha hr, weight_le_height hb hf ha hs]

/-- A left exit at y forces a small backward increment. -/
theorem exit_left_bound (hz : z ≤ x) (hxy : x ≤ y)
    (he : rightExit B f (n+1) y ≤ z) :
    height B f (n+1) y - height B f (n+1) x ≤
      passage B (n+1) z y - passage B (n+1) z x := by
  obtain ⟨u, hu, hu'⟩ := ((right_exit hb hf ha (n+1)).1 y).1
  apply le_sub_comm.mp
  refine csSup_le (path_exists B n hz) ?_
  intro v hv
  obtain ⟨r, s, hr, hs, hrs⟩ := path_crossing he hxy hu hv
  linarith only [hrs, hu', weight_le_height hb hf ha hr, weight_le_passage hb hf ha hs]

end
end StationaryHorizon
