import Mathlib.Tactic

open Set

namespace StationaryHorizon

noncomputable section

abbrev GridRow := ℤ → ℝ
abbrev GridWeights := ℕ → GridRow

/-- One step upward, then any number of steps to the right. The bottom
row is the boundary and does not contribute a bulk weight. -/
inductive GridWeight (Y : GridWeights) (k : ℤ) : ℕ → ℤ → ℝ → Prop
  | start : GridWeight Y k 0 k 0
  | step {n j v m} (p : GridWeight Y k n j v) (hj : j ≤ m) :
    GridWeight Y k (n+1) m (v + ∑ i ∈ Finset.Icc j m, Y (n+1) i)

theorem GridWeight.left {Y : GridWeights} {k m : ℤ} {n : ℕ} {v : ℝ}
    (p : GridWeight Y k n m v) : k ≤ m := by
  induction p with
  | start => exact le_rfl
  | step _ hj ih => exact ih.trans hj

theorem grid_finite (Y : GridWeights) (k : ℤ) (n : ℕ) (m : ℤ) :
    {v | GridWeight Y k n m v}.Finite := by
  induction n generalizing m with
  | zero =>
    apply (finite_singleton (0 : ℝ)).subset
    intro v hv
    cases hv
    rfl
  | succ n ih =>
    apply ((finite_Icc k m).biUnion (fun j _ => (ih j).image
      (fun v => v + ∑ i ∈ Finset.Icc j m, Y (n+1) i))).subset
    intro v hv
    cases hv with
    | @step _ j w _ p hj =>
      exact mem_iUnion₂.mpr ⟨j,⟨p.left,hj⟩,w,p,rfl⟩

def gridLPP (Y : GridWeights) (k : ℤ) (n : ℕ) (m : ℤ) :=
  sSup {v | GridWeight Y k n m v}

theorem grid_max (Y : GridWeights) (k : ℤ) (n : ℕ) (m : ℤ) (h : k ≤ m) :
    IsGreatest {v | GridWeight Y k (n+1) m v} (gridLPP Y k (n+1) m) := by
  have hn : {v | GridWeight Y k (n+1) m v}.Nonempty := by
    induction n with
    | zero => exact ⟨_,GridWeight.step GridWeight.start h⟩
    | succ n ih =>
      obtain ⟨w,p⟩ := ih
      exact ⟨_,GridWeight.step p le_rfl⟩
  exact hn.isGreatest_csSup (grid_finite Y k (n+1) m)

/-- Half-plane scores, including the boundary height at the last
boundary site visited. -/
def gridScores (Y : GridWeights) (h : GridRow) (n : ℕ) (m : ℤ) :=
  {u | ∃ k v, GridWeight Y k n m v ∧ u = h k + v}

def gridHeight (Y : GridWeights) (h : GridRow) (n : ℕ) (m : ℤ) :=
  sSup (gridScores Y h n m)

def GridFinite (Y : GridWeights) (h : GridRow) :=
  ∀ n m, BddAbove (gridScores Y h n m)

theorem grid_nonempty (Y : GridWeights) (h : GridRow) (n : ℕ) (m : ℤ) :
    (gridScores Y h n m).Nonempty := by
  cases n with
  | zero => exact ⟨_,m,0,.start,rfl⟩
  | succ n => exact ⟨_,m,_,(grid_max Y m n m le_rfl).1,rfl⟩

theorem grid_boundary (Y : GridWeights) (h : GridRow) :
    gridHeight Y h 0 = h := by
  funext m
  have hm : IsGreatest (gridScores Y h 0 m) (h m) := by
    refine ⟨⟨m,0,.start,by simp⟩,?_⟩
    rintro _ ⟨k,v,p,rfl⟩
    cases p
    simp
  exact hm.csSup_eq

theorem GridFinite.variational {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) (m : ℤ) :
    gridHeight Y h (n+1) m =
      sSup {u | ∃ k ≤ m, u = h k + gridLPP Y k (n+1) m} := by
  let A := {u | ∃ k ≤ m, u = h k + gridLPP Y k (n+1) m}
  have ha : A ⊆ gridScores Y h (n+1) m := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,_,(grid_max Y k n m hk).1,rfl⟩
  have hne : A.Nonempty := ⟨_,m,le_rfl,rfl⟩
  refine le_antisymm ?_ (csSup_le_csSup (hf _ _) hne ha)
  apply csSup_le (grid_nonempty _ _ _ _)
  rintro _ ⟨k,v,p,rfl⟩
  exact (add_le_add_right ((grid_max Y k n m p.left).2 p) (h k)).trans
    (le_csSup ((hf _ _).mono ha) ⟨k,p.left,rfl⟩)

end

end StationaryHorizon
