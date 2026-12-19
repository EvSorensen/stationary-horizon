import StationaryHorizon.GridWeight

open Set

namespace StationaryHorizon

noncomputable section

def gridDiff (F : GridRow) : GridRow := fun m => F m - F (m-1)

theorem grid_telescope (F : GridRow) {k m : ℤ} (h : k ≤ m) :
    ∑ i ∈ Finset.Ioc k m, gridDiff F i = F m - F k := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = k + n := ⟨(m-k).toNat,by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Finset.Ioc k (k + (↑(n+1 : ℕ) : ℤ)) =
        insert (k + n + 1) (Finset.Ioc k (k+n)) := by
      ext i
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by simp),ih]
    simp only [gridDiff,add_sub_cancel_right,Nat.cast_succ,← add_assoc]
    ring

/-- Unrolled sojourn time. Subtract the arrival time at m in (202)
so the formula depends only on increments through m. -/
def sojournScores (ω I : GridRow) (m : ℤ) :=
  {u | ∃ k ≤ m, u = (∑ i ∈ Finset.Icc k m, ω i) - ∑ i ∈ Finset.Ioc k m, I i}

def gridS (ω I : GridRow) (m : ℤ) := sSup (sojournScores ω I m)

def gridD (ω I : GridRow) (m : ℤ) := I m + gridS ω I m - gridS ω I (m-1)

theorem sojourn_nonempty (ω I : GridRow) (m : ℤ) :
    (sojournScores ω I m).Nonempty := ⟨_,m,le_rfl,rfl⟩

theorem GridFinite.extend {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) {j m : ℤ} (hj : j ≤ m) :
    gridHeight Y h n j + ∑ i ∈ Finset.Icc j m, Y (n+1) i ≤ gridHeight Y h (n+1) m := by
  apply (le_sub_iff_add_le).mp
  apply csSup_le (grid_nonempty _ _ _ _)
  rintro _ ⟨k,v,p,rfl⟩
  rw [le_sub_iff_add_le,add_assoc]
  exact le_csSup (hf _ _) ⟨k,_,p.step hj,rfl⟩

theorem GridFinite.sojourn_bound {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) (m : ℤ) : gridHeight Y h (n+1) m - gridHeight Y h n m ∈
      upperBounds (sojournScores (Y (n+1)) (gridDiff (gridHeight Y h n)) m) := by
  rintro _ ⟨j,hj,rfl⟩
  rw [grid_telescope _ hj]
  linarith only [hf.extend n hj]

theorem GridFinite.sojourn {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) (m : ℤ) :
    gridS (Y (n+1)) (gridDiff (gridHeight Y h n)) m =
      gridHeight Y h (n+1) m - gridHeight Y h n m := by
  refine le_antisymm (csSup_le (sojourn_nonempty _ _ _) (hf.sojourn_bound n m)) ?_
  rw [sub_le_iff_le_add]
  apply csSup_le (grid_nonempty _ _ _ _)
  rintro _ ⟨k,v,p,rfl⟩
  cases p with
  | @step _ j w _ q hj =>
    have hs := le_csSup (s := sojournScores (Y (n+1)) (gridDiff (gridHeight Y h n)) m)
      ⟨_,hf.sojourn_bound n m⟩ (show (∑ i ∈ Finset.Icc j m, Y (n+1) i) -
        ∑ i ∈ Finset.Ioc j m, gridDiff (gridHeight Y h n) i ∈ _ from ⟨j,hj,rfl⟩)
    rw [grid_telescope _ hj] at hs
    have hw : h k + w ≤ gridHeight Y h n j := le_csSup (hf n j) ⟨k,w,q,rfl⟩
    unfold gridS
    linarith only [hw,hs]

def rowDepartures (Y : GridWeights) (h : GridRow) : ℕ → GridRow
  | 0 => gridDiff h
  | n+1 => gridD (Y (n+1)) (rowDepartures Y h n)

theorem GridFinite.departures {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) : rowDepartures Y h n = gridDiff (gridHeight Y h n) := by
  induction n with
  | zero => rw [grid_boundary]; rfl
  | succ n ih =>
    funext m
    rw [rowDepartures,ih,gridD,hf.sojourn,hf.sojourn]
    unfold gridDiff
    ring

/-- Lemma C.2. No signs, independence or distributional assumptions
are needed for either identity. -/
theorem lattice_queue {Y : GridWeights} {h : GridRow} (hf : GridFinite Y h)
    (n : ℕ) (m : ℤ) :
    rowDepartures Y h (n+1) m = gridHeight Y h (n+1) m - gridHeight Y h (n+1) (m-1) ∧
    gridS (Y (n+1)) (rowDepartures Y h n) m =
      gridHeight Y h (n+1) m - gridHeight Y h n m := by
  rw [hf.departures,hf.departures]
  exact ⟨rfl,hf.sojourn n m⟩

end

end StationaryHorizon
