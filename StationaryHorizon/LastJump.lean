module

public import StationaryHorizon.BLPP

@[expose] public section

open Filter Set PathLaws.Queues

namespace StationaryHorizon

/-- The last-jump variational recursion, with an attaining jump. -/
theorem last_jump {B : ℕ → PinnedPath} {f : PinnedPath} {a : ℝ}
    (hb : ∀ i, has_left_slope (B i) 0) (hf : has_left_slope f a) (ha : 0 < a)
    (n : ℕ) (y : ℝ) :
    IsGreatest ((fun x => height B f n x + increment (B n) x y) '' Iic y)
      (height B f (n+1) y) := by
  have h := ((blpp_recursion hb hf ha (n+1)).2 y).1
  have hp (x) := ((blpp_recursion hb hf ha n).2 x).1
  have bound (x : ℝ) (hx : x ≤ y) :
      height B f n x + increment (B n) x y ≤ height B f (n+1) y :=
    h.2 ⟨x, hx, _, (hp x).1, rfl⟩
  constructor
  · obtain ⟨x, hx, s, hs, he⟩ := h.1
    refine ⟨x, hx, le_antisymm (bound x hx) ?_⟩
    exact he.trans_le (add_le_add_left ((hp x).2 hs) _)
  · rintro _ ⟨x, hx, rfl⟩
    exact bound x hx

end StationaryHorizon
