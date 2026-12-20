module

public import StationaryHorizon.LastJump

@[expose] public section

open Set PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {B : ℕ → PinnedPath} {f g : PinnedPath} {a b : ℝ}

/-- Retain the first coordinate z of a path and its weight w above the boundary. -/
def pathWeight (B : ℕ → PinnedPath) (z : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, y, w => z = y ∧ w = 0
  | n+1, y, w => ∃ x ≤ y, ∃ v, pathWeight B z n x v ∧ w = v + increment (B n) x y

theorem score_iff (B : ℕ → PinnedPath) (f : PinnedPath) (n : ℕ) (y s : ℝ) :
    s ∈ scores B f n y ↔ ∃ z w, pathWeight B z n y w ∧ s = f z + w := by
  induction n generalizing y s with
  | zero => simp [scores, pathWeight]
  | succ n ih =>
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩
      obtain ⟨z, w, hw, rfl⟩ := (ih x r).mp hr
      exact ⟨z, _, ⟨x, hx, w, hw, rfl⟩, add_assoc _ _ _⟩
    · rintro ⟨z, w, ⟨x, hx, v, hv, rfl⟩, rfl⟩
      exact ⟨x, hx, _, (ih x _).mpr ⟨z, v, hv, rfl⟩, (add_assoc _ _ _).symm⟩

def exits (B : ℕ → PinnedPath) (f : PinnedPath) (n : ℕ) (y : ℝ) : Set ℝ :=
  {z | ∃ w, pathWeight B z n y w ∧ height B f n y = f z + w}

def rightExit (B : ℕ → PinnedPath) (f : PinnedPath) (n : ℕ) (y : ℝ) :=
  sSup (exits B f n y)

def jumps (B : ℕ → PinnedPath) (f : PinnedPath) (n : ℕ) (y : ℝ) : Set ℝ :=
  {x | x ≤ y ∧ height B f n x + increment (B n) x y = height B f (n+1) y}

variable (hb : ∀ i, has_left_slope (B i) 0) (hf : has_left_slope f a) (ha : 0 < a)
include hb hf ha

theorem height_continuous (n : ℕ) : Continuous (height B f n) := by
  have he : height B f n = fun y => profile B f n y + height B f n 0 :=
    funext fun y => sub_eq_iff_eq_add.mp ((blpp_recursion hb hf ha n).2 y).2
  rw [he]
  exact (profile B f n).1.continuous.add continuous_const

theorem exits_succ (n : ℕ) (y z : ℝ) :
    z ∈ exits B f (n+1) y ↔ ∃ x ∈ jumps B f n y, z ∈ exits B f n x := by
  constructor
  · rintro ⟨w, ⟨x, hx, v, hv, rfl⟩, he⟩
    have h₁ := ((blpp_recursion hb hf ha n).2 x).1.2
      ((score_iff B f n x _).mpr ⟨z, v, hv, rfl⟩)
    have h₂ : height B f n x + increment (B n) x y ≤ height B f (n+1) y :=
      (last_jump hb hf ha n y).2 ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, v, hv, ?_⟩ <;> linarith only [he, h₁, h₂]
  · rintro ⟨x, ⟨hx, he⟩, v, hv, he'⟩
    exact ⟨_, ⟨x, hx, v, hv, rfl⟩, by rw [← he, he', add_assoc]⟩

theorem right_jump (n : ℕ) (y : ℝ) :
    IsGreatest (jumps B f n y) (sSup (jumps B f n y)) := by
  obtain ⟨x, hx, he⟩ := (last_jump hb hf ha n y).1
  have hn : (jumps B f n y).Nonempty := ⟨x, hx, he⟩
  have hu : BddAbove (jumps B f n y) := ⟨y, fun _ h => h.1⟩
  have hc : IsClosed (jumps B f n y) :=
    isClosed_Iic.inter (isClosed_eq ((height_continuous hb hf ha n).add
      (continuous_const.sub (B n).1.continuous)) continuous_const)
  exact ⟨hc.csSup_mem hn hu, fun _ h => le_csSup hu h⟩

theorem right_jump_mono (n : ℕ) : Monotone (fun y => sSup (jumps B f n y)) := by
  intro x y hxy
  obtain ⟨⟨hx, he⟩, _⟩ := right_jump hb hf ha n x
  obtain ⟨⟨hy, he'⟩, hm⟩ := right_jump hb hf ha n y
  by_contra! h
  have h₁ : height B f n (sSup (jumps B f n y)) + increment (B n) (sSup (jumps B f n y)) x ≤
      height B f (n+1) x := (last_jump hb hf ha n x).2 ⟨_, h.le.trans hx, rfl⟩
  have h₂ : height B f n (sSup (jumps B f n x)) + increment (B n) (sSup (jumps B f n x)) y ≤
      height B f (n+1) y := (last_jump hb hf ha n y).2 ⟨_, hx.trans hxy, rfl⟩
  apply h.not_ge
  refine hm ⟨hx.trans hxy, ?_⟩
  unfold increment at *
  linarith only [he, he', h₁, h₂]

/-- The rightmost maximizer exists and increases weakly with the endpoint.
Choosing the last jump first avoids a planar crossing argument. -/
theorem right_exit (n : ℕ) :
    (∀ y, IsGreatest (exits B f n y) (rightExit B f n y)) ∧ Monotone (rightExit B f n) := by
  induction n with
  | zero =>
    have he (y : ℝ) : exits B f 0 y = {y} := by
      ext z
      simp [exits, pathWeight, height, scores]
      rintro rfl
      rfl
    simp [rightExit, he, isGreatest_singleton, Monotone]
  | succ n ih =>
    have hm (y) : IsGreatest (exits B f (n+1) y) (rightExit B f n (sSup (jumps B f n y))) := by
      refine ⟨(exits_succ hb hf ha n y _).mpr ⟨_, (right_jump hb hf ha n y).1, (ih.1 _).1⟩, ?_⟩
      intro z hz
      obtain ⟨x, hx, hx'⟩ := (exits_succ hb hf ha n y z).mp hz
      exact ((ih.1 x).2 hx').trans (ih.2 ((right_jump hb hf ha n y).2 hx))
    have he : rightExit B f (n+1) = rightExit B f n ∘ fun y => sSup (jumps B f n y) :=
      funext fun y => (hm y).csSup_eq
    rw [he]
    exact ⟨hm, ih.2.comp (right_jump_mono hb hf ha n)⟩

end
end StationaryHorizon
