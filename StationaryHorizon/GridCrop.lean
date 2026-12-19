import StationaryHorizon.GridWalk

namespace StationaryHorizon

variable {Y : GridWeights} {h : GridRow} {k j m : ℤ} {n : ℕ} {v : ℝ}

theorem GridWeight.walk (p : GridWeight Y k n m v) (h : GridRow) :
    ∃ q, GridWalk Y (gridHeight Y h) gridOrigin 0 n m q (h k + v) := by
  induction p with
  | start =>
    rw [show h k + 0 = gridHeight Y h 0 k - 0 by rw [grid_boundary]; ring]
    exact ⟨_,GridWalk.stop rfl⟩
  | @step n j v m p hj ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = j+d := ⟨(m-j).toNat,by omega⟩
    clear hj
    induction d with
    | zero =>
      simp only [Nat.cast_zero,add_zero,Finset.Icc_self,Finset.sum_singleton]
      rw [show h k + (v + Y (n+1) j) = Y (n+1) j + (h k + v) by ring]
      exact ⟨_,.step (by simp [gridOrigin]) (.inl rfl) hq⟩
    | succ d ih =>
      obtain ⟨l,hl⟩ := ih
      have he : Finset.Icc j (j + (↑(d+1 : ℕ) : ℤ)) =
          insert (j + (↑(d+1 : ℕ) : ℤ)) (Finset.Icc j (j+d)) := by
        ext i
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [he,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show h k + (v + (Y (n+1) (j + (↑(d+1 : ℕ) : ℤ)) +
            ∑ i ∈ Finset.Icc j (j+d), Y (n+1) i)) =
          Y (n+1) (j + (↑(d+1 : ℕ) : ℤ)) + (h k + (v +
            ∑ i ∈ Finset.Icc j (j+d), Y (n+1) i)) by ring]
      exact ⟨_,GridWalk.step (j := j+d) (by simp [gridOrigin])
        (.inr (Prod.ext rfl (by dsimp; omega))) hl⟩

/-- The half-plane variational maximum is attained by an upward and
rightward walk with its actual boundary value. -/
theorem GridAttained.walk (ha : GridAttained Y h) (n : ℕ) (m : ℤ) :
    ∃ q, GridWalk Y (gridHeight Y h) gridOrigin 0 n m q (gridHeight Y h n m) := by
  obtain ⟨i,w,p,he⟩ := (ha n m).1
  rw [he]
  exact p.walk h

def insideGrid (k : ℤ) (u : ℕ × ℤ) : Bool := decide (0 < u.1 ∧ k < u.2)

theorem GridWalk.crop {q : GridTrail}
    (p : GridWalk Y (gridHeight Y h) gridOrigin 0 n m q v)
    (hr : GridRecursion Y (gridHeight Y h)) (hv : v = gridHeight Y h n m) (k : ℤ) :
    ∃ l, GridWalk Y (gridHeight Y h) (gridAxes k) (h k) n m l (v - h k) ∧
      q.takeWhile (insideGrid k) = l.takeWhile (insideGrid k) := by
  induction p with
  | @stop n m hb =>
    refine ⟨_,?_,rfl⟩
    rw [sub_zero]
    exact .stop (.inl hb)
  | @step n m i j q w hb e p ih =>
    by_cases hm : m ≤ k
    · rw [hv]
      refine ⟨_,.stop (.inr hm),?_⟩
      simp [List.takeWhile,insideGrid,not_lt.mpr hm]
    have hh := (p.prefix hr e (by rw [add_zero,hv])).1
    rw [add_zero] at hh
    obtain ⟨l,hl,he⟩ := ih hh
    rw [add_sub_assoc]
    refine ⟨_,.step (by simp [gridAxes,hm]) e hl,?_⟩
    have hi : insideGrid k (n+1,m) = true := by simp [insideGrid,lt_of_not_ge hm]
    simp only [List.takeWhile,hi,he]

end StationaryHorizon
