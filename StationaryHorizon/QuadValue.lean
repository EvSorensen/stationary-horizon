import StationaryHorizon.GridRegion

open MeasureTheory Set

namespace StationaryHorizon

noncomputable section

/-- Quadrant height in row n and column m. Both boundary inputs and
the bulk array start with index zero at the first positive site. -/
def quadValue (p : GridRegion) : ℕ → ℕ → ℝ
  | 0, m => ∑ i ∈ Finset.range m, p.2 i
  | n+1, 0 => ∑ i ∈ Finset.range (n+1), (p.1 i).1
  | n+1, m+1 => (p.1 n).2 m + max (quadValue p n (m+1)) (quadValue p (n+1) m)

/-- Trace all maximizing predecessors, including both in case of a
tie. True selects the vertical boundary, false the horizontal. -/
def quadExit (p : GridRegion) (v : Bool) : ℕ → ℕ → Prop
  | 0, m => v = false ∧ 0 < m
  | _+1, 0 => v = true
  | n+1, m+1 =>
    (quadValue p (n+1) m ≤ quadValue p n (m+1) ∧ quadExit p v n (m+1)) ∨
    (quadValue p n (m+1) ≤ quadValue p (n+1) m ∧ quadExit p v (n+1) m)

theorem quad_exit_cases (p : GridRegion) (n m : ℕ) (h : 0 < n+m) :
    quadExit p true n m ∨ quadExit p false n m := by
  induction n generalizing m with
  | zero => right; rw [quadExit]; exact ⟨rfl,by omega⟩
  | succ n ih =>
    induction m with
    | zero => left; rw [quadExit]
    | succ m hj =>
      rw [quadExit,quadExit]
      rcases le_total (quadValue p (n+1) m) (quadValue p n (m+1)) with hh|hh
      · rcases ih (m+1) (by omega) with he|he
        · exact .inl (.inl ⟨hh,he⟩)
        · exact .inr (.inl ⟨hh,he⟩)
      · rcases hj (by omega) with he|he
        · exact .inl (.inr ⟨hh,he⟩)
        · exact .inr (.inr ⟨hh,he⟩)

theorem measurable_quadValue (n m : ℕ) : Measurable (fun p => quadValue p n m) := by
  induction n generalizing m with
  | zero =>
    simp only [quadValue]
    fun_prop
  | succ n ih =>
    induction m with
    | zero =>
      simp only [quadValue]
      fun_prop
    | succ m hj =>
      simp only [quadValue]
      exact Measurable.add (by fun_prop) ((ih (m+1)).max hj)

theorem measurable_quadExit (v : Bool) (n m : ℕ) :
    MeasurableSet {p | quadExit p v n m} := by
  induction n generalizing m with
  | zero => simp only [quadExit]; exact MeasurableSet.const _
  | succ n ih =>
    induction m with
    | zero => simp only [quadExit]; exact MeasurableSet.const _
    | succ m hj =>
      have ha := measurable_quadValue (n+1) m
      have hb := measurable_quadValue n (m+1)
      simp only [quadExit]
      exact ((measurableSet_le ha hb).inter (ih (m+1))).union
        ((measurableSet_le hb ha).inter hj)

end

end StationaryHorizon
