import StationaryHorizon.GridRegular

namespace StationaryHorizon

/-- The last boundary column of a maximizing path, allowing ties. -/
def GridWinner (Y : GridWeights) (h : GridRow) (n : ℕ) (m k : ℤ) :=
  ∃ w, GridWeight Y k n m w ∧ h k + w = gridHeight Y h n m

variable {Y : GridWeights} {h : GridRow} {n : ℕ} {m k : ℤ}

theorem GridWinner.left (hw : GridWinner Y h n m k) : k ≤ m := by
  obtain ⟨_,p,_⟩ := hw
  exact p.left

theorem GridAttained.winner (ha : GridAttained Y h) (n : ℕ) (m : ℤ) :
    ∃ k, GridWinner Y h n m k := by
  obtain ⟨k,w,p,he⟩ := (ha n m).1
  exact ⟨k,w,p,he.symm⟩

theorem grid_winner_iff (ha : GridAttained Y h) :
    GridWinner Y h (n+1) m k ↔ k ≤ m ∧
      h k + gridLPP Y k (n+1) m = gridHeight Y h (n+1) m := by
  constructor
  · rintro ⟨w,p,he⟩
    have hg := grid_max Y k n m p.left
    refine ⟨p.left,le_antisymm ((ha _ _).2 ⟨k,_,hg.1,rfl⟩) ?_⟩
    rw [← he]
    exact add_le_add_right (hg.2 p) _
  rintro ⟨hk,he⟩
  exact ⟨_,(grid_max Y k n m hk).1,he⟩

theorem GridWinner.predecessor (hr : GridRegular Y h)
    (hw : GridWinner Y h (n+1) m k) :
    (gridHeight Y h (n+1) (m-1) ≤ gridHeight Y h n m ∧ GridWinner Y h n m k) ∨
    (gridHeight Y h n m ≤ gridHeight Y h (n+1) (m-1) ∧ GridWinner Y h (n+1) (m-1) k) := by
  obtain ⟨v,p,he⟩ := hw
  rw [hr.corner n m] at he
  cases p with
  | @step _ j w _ q hj =>
    rcases hj.eq_or_lt with rfl|hj
    · rw [Finset.Icc_self,Finset.sum_singleton] at he
      have hu : h k + w ≤ gridHeight Y h n j := (hr.attained n j).2 ⟨k,w,q,rfl⟩
      have h₁ := le_max_left (gridHeight Y h n j) (gridHeight Y h (n+1) (j-1))
      have h₂ := le_max_right (gridHeight Y h n j) (gridHeight Y h (n+1) (j-1))
      exact .inl ⟨by linarith only [hu,he,h₂],w,q,by linarith only [hu,he,h₁]⟩
    have hi : Finset.Icc j m = insert m (Finset.Icc j (m-1)) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [hi,Finset.sum_insert (by simp)] at he
    have hu : h k + (w + ∑ i ∈ Finset.Icc j (m-1), Y (n+1) i) ≤
        gridHeight Y h (n+1) (m-1) :=
      (hr.attained _ _).2 ⟨k,_,q.step (m := m-1) (by omega),rfl⟩
    have h₁ := le_max_left (gridHeight Y h n m) (gridHeight Y h (n+1) (m-1))
    have h₂ := le_max_right (gridHeight Y h n m) (gridHeight Y h (n+1) (m-1))
    exact .inr ⟨by linarith only [hu,he,h₁],_,q.step (by omega),by linarith only [hu,he,h₂]⟩

end StationaryHorizon
