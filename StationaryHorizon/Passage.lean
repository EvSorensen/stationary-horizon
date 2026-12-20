module

public import StationaryHorizon.Crossing
public import PathLaws.LastPassage.FiniteAdjacentRowSeam

@[expose] public section

open Set PathLaws.Queues PathLaws.DL

namespace StationaryHorizon

noncomputable section

def rows (B : ℕ → PinnedPath) (n : ℕ) : RowProfiles n := fun j => (B j.val).1

private theorem one_row (f : RowProfiles 0) (xy : TimeInterval) (t : jumpSimplex 0 xy) :
    pathLength f xy t = f 0 xy.val.2 - f 0 xy.val.1 := by
  simp [pathLength, PathLaws.Simplex.withEndpoints]
  exact congrArg (f 0) (Fin.snoc_last (α := fun _ => ℝ) (p := t.val) (x := xy.val.2))

/-- Appending the last horizontal segment agrees with the upstream finite sum. -/
private theorem split_last (B : ℕ → PinnedPath) (n : ℕ) (xy : TimeInterval)
    (z : Icc xy.val.1 xy.val.2) (t : jumpSimplex (n+1) xy)
    (l : jumpSimplex n (xy.leftOfSeam z))
    (hl : ∀ i : Fin n, t.val i.castSucc = l.val i)
    (hz : t.val (Fin.last n) = z.val) :
    pathLength (rows B (n+1)) xy t =
      pathLength (rows B n) (xy.leftOfSeam z) l + increment (B (n+1)) z xy.val.2 := by
  obtain ⟨r, hr⟩ := jumpSimplex_nonempty_ordinary 0 (xy.rightOfSeam z)
  rw [pathLength_split_adjacent_rows (a := n) (b := 0) (rows B (n+1)) xy z t l
    ⟨r, hr⟩ hl hz (fun i => Fin.elim0 i), one_row]
  rfl

/-- The recursive paths give exactly the range of DOV's jump-simplex
functional, including coincident jumps and intervals of length zero. -/
theorem pathWeight_iff (B : ℕ → PinnedPath) (n : ℕ) (xy : TimeInterval) (u : ℝ) :
    pathWeight B xy.val.1 (n+1) xy.val.2 u ↔ u ∈ range (pathLength (rows B n) xy) := by
  induction n generalizing xy u with
  | zero =>
    constructor
    · rintro ⟨x, _, w, ⟨hx, hw⟩, he⟩
      obtain ⟨t, ht⟩ := jumpSimplex_nonempty_ordinary 0 xy
      refine ⟨⟨t, ht⟩, ?_⟩
      rw [one_row, he, ← hx, hw]
      exact (zero_add (increment (B 0) xy.val.1 xy.val.2)).symm
    · rintro ⟨t, rfl⟩
      refine ⟨_, xy.property, 0, ⟨rfl, rfl⟩, ?_⟩
      rw [one_row]
      exact (zero_add (increment (B 0) xy.val.1 xy.val.2)).symm
  | succ n ih =>
    constructor
    · rintro ⟨x, hx, v, hv, rfl⟩
      let z : Icc xy.val.1 xy.val.2 := ⟨x, path_order hv, hx⟩
      obtain ⟨l, hl⟩ := (ih (xy.leftOfSeam z) v).mp hv
      obtain ⟨r, hr⟩ := jumpSimplex_nonempty_ordinary 0 (xy.rightOfSeam z)
      let t : jumpSimplex (n+1) xy := ⟨_, adjacent_rows_glue_mem (a := n) (b := 0) xy z l ⟨r, hr⟩⟩
      have h₁ (i : Fin n) : t.val i.castSucc = l.val i :=
        Fin.append_left l.val (Fin.cons z.val r) i
      have h₂ : t.val (Fin.last n) = z.val := by
        change Fin.append l.val (Fin.cons z.val r) (Fin.natAdd n 0) = z.val
        rw [Fin.append_right, Fin.cons_zero]
      exact ⟨t, by rw [split_last B n xy z t l h₁ h₂, hl]⟩
    · rintro ⟨t, rfl⟩
      let z : Icc xy.val.1 xy.val.2 := ⟨t.val (Fin.last n), t.property.1.1 _, t.property.1.2 _⟩
      let l : jumpSimplex n (xy.leftOfSeam z) :=
        ⟨fun i => t.val i.castSucc, ⟨⟨fun i => t.property.1.1 _,
          fun i => t.property.2 (Fin.le_last i.castSucc)⟩,
          fun _ _ h => t.property.2 (Fin.castSucc_le_castSucc_iff.mpr h)⟩⟩
      exact ⟨z.val, z.property.2, _, (ih (xy.leftOfSeam z) _).mpr ⟨l, rfl⟩,
        split_last B n xy z t l (fun _ => rfl) rfl⟩

theorem passage_eq_lastPassage (B : ℕ → PinnedPath) (n : ℕ) (xy : TimeInterval) :
    passage B (n+1) xy.val.1 xy.val.2 = lastPassage (rows B n) xy :=
  congrArg sSup (Set.ext (pathWeight_iff B n xy))

end
end StationaryHorizon
