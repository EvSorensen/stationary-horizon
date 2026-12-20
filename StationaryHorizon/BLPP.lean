module

public import StationaryHorizon.Horizon

@[expose] public section

/-! Variational BLPP with a boundary profile. Index 0 denotes the first
environment line above the boundary. A score in the successor set appends
one horizontal segment to a path ending at x on the preceding level. -/

open Filter Set PathLaws.Queues

namespace StationaryHorizon

noncomputable section

def scores (B : ℕ → PinnedPath) (f : PinnedPath) : ℕ → ℝ → Set ℝ
  | 0, y => {f y}
  | n+1, y => {r | ∃ x ≤ y, ∃ s ∈ scores B f n x, r = s + increment (B n) x y}

def height (B : ℕ → PinnedPath) (f : PinnedPath) (n : ℕ) (y : ℝ) :=
  sSup (scores B f n y)

def profile (B : ℕ → PinnedPath) (f : PinnedPath) : ℕ → PinnedPath
  | 0 => f
  | n+1 => (queue (B n, profile B f n)).2

theorem past_attained {u : ℝ → ℝ} (hc : Continuous u) (ht : Tendsto u atBot atBot) (y : ℝ) :
    ∃ x ≤ y, u x = pastMax u y := by
  obtain ⟨l, hl⟩ := eventually_atBot.mp (ht.eventually (eventually_le_atBot (u y)))
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := min l y) (b := y)).exists_isMaxOn
    ⟨y, min_le_right _ _, le_rfl⟩ hc.continuousOn
  refine ⟨x, hx.2, le_antisymm (le_csSup (past_bdd hc ht y) ⟨x,hx.2,rfl⟩)
    (csSup_le (nonempty_Iic.image u) ?_)⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases le_total z l with h | h
  · exact (hl z h).trans (hm ⟨min_le_right _ _, le_rfl⟩)
  · exact hm ⟨(min_le_left _ _).trans h, hz⟩

/-- The supremum is attained and the zero-pinned height is exactly the
iterated departure, simultaneously at every endpoint and layer. -/
theorem blpp_recursion {B : ℕ → PinnedPath} {f : PinnedPath} {a : ℝ}
    (hb : ∀ i, has_left_slope (B i) 0) (hf : has_left_slope f a) (ha : 0 < a) (n : ℕ) :
    has_left_slope (profile B f n) a ∧
    ∀ y, IsGreatest (scores B f n y) (height B f n y) ∧
      height B f n y - height B f n 0 = profile B f n y := by
  induction n with
  | zero =>
    refine ⟨hf, fun y => ?_⟩
    simp [scores, height, profile, f.2, isGreatest_singleton]
  | succ n ih =>
    obtain ⟨hd, _, hs⟩ := queue_slopes (hb n) ih.1 ha
    let u := (profile B f n : ℝ → ℝ) - (B n : ℝ → ℝ)
    have hc : Continuous u := (profile B f n).1.continuous.sub (B n).1.continuous
    have ht : Tendsto u atBot atBot := queue_tail hd
    have hmax (y : ℝ) : IsGreatest (scores B f (n+1) y)
        (height B f n 0 + B n y + pastMax u y) := by
      constructor
      · obtain ⟨x, hx, he⟩ := past_attained hc ht y
        refine ⟨x, hx, height B f n x, (ih.2 x).1.1, ?_⟩
        change profile B f n x - B n x = _ at he
        unfold increment
        linarith only [he, (ih.2 x).2]
      · rintro r ⟨x, hx, s, hs', rfl⟩
        have hle : profile B f n x - B n x ≤ pastMax u y :=
          le_csSup (past_bdd hc ht y) ⟨x, hx, rfl⟩
        unfold increment
        linarith only [hle, (ih.2 x).2, (ih.2 x).1.2 hs']
    have he (y) : height B f (n+1) y = height B f n 0 + B n y + pastMax u y :=
      (hmax y).csSup_eq
    refine ⟨hs, fun y => ⟨by rw [he]; exact hmax y, ?_⟩⟩
    rw [he, he, profile, queue_phi hd, (B n).2]
    unfold u
    ring

end
end StationaryHorizon
