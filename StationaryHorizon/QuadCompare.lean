import StationaryHorizon.QuadValue

namespace StationaryHorizon

noncomputable section

/-- The horizontal and vertical input rates are w and 1-z. All rate
pairs share one array of unit exponentials. -/
def quadScale (p : GridRegion) (w z : ℝ) : GridRegion :=
  (fun j => (|(p.1 j).1|/(1-z),(p.1 j).2),fun i => |p.2 i|/w)

def quadScaledHeight (p : GridRegion) (n m : ℕ) (w z : ℝ) :=
  quadValue (quadScale p w z) n m

/-- Only the weights along the selected boundary must improve.
The other boundary can change arbitrarily. -/
theorem quad_exit_compare {p : GridRegion} {v : Bool} {n m : ℕ} {w z u t : ℝ}
    (he : quadExit (quadScale p w z) v n m)
    (hh : v = false → 0 < u ∧ u ≤ w) (hv : v = true → z ≤ t ∧ t < 1) :
    quadScaledHeight p n m w z ≤ quadScaledHeight p n m u t := by
  unfold quadScaledHeight
  induction n generalizing m with
  | zero =>
    rw [quadExit] at he
    obtain ⟨hu,hw⟩ := hh he.1
    rw [quadValue,quadValue]
    exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (abs_nonneg _) hu hw
  | succ n ih =>
    induction m with
    | zero =>
      rw [quadExit] at he
      obtain ⟨hz,ht⟩ := hv he
      rw [quadValue,quadValue]
      exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (abs_nonneg _)
        (sub_pos.mpr ht) (sub_le_sub_left hz _)
    | succ m hj =>
      rw [quadValue,quadValue]
      apply add_le_add (le_refl _)
      rw [quadExit] at he
      rcases he with ⟨hl,h⟩|⟨hl,h⟩
      · rw [max_eq_left hl]
        exact (ih h).trans (le_max_left _ _)
      · rw [max_eq_right hl]
        exact (hj h).trans (le_max_right _ _)

theorem quad_horizontal_eq {p : GridRegion} {n m : ℕ} {z u a : ℝ}
    (hu : 0 < u) (hz : u ≤ z)
    (he : quadExit (quadScale p z z) false n m) (h : 0 < n+m) (ht : a ≤ z) (hz' : z < 1) :
    quadScaledHeight p n m u z = quadScaledHeight p n m u a := by
  apply le_antisymm
  · rcases quad_exit_cases (quadScale p u z) n m h with hv|hh
    · exact (quad_exit_compare (u := z) (t := z) hv (by simp) (by simp [hz'])).trans
        (quad_exit_compare he (by simp [hu,hz]) (by simp))
    exact quad_exit_compare hh (by simp [hu]) (by simp)
  rcases quad_exit_cases (quadScale p u a) n m h with hv|hh
  · exact quad_exit_compare hv (by simp) (by simp [ht,hz'])
  exact quad_exit_compare hh (by simp [hu]) (by simp)

theorem quad_vertical_eq {p : GridRegion} {n m : ℕ} {z u a : ℝ}
    (hz : 0 < z) (hu : z ≤ u) (hu' : u < 1)
    (he : quadExit (quadScale p z z) true n m) (h : 0 < n+m) (ht : z ≤ a) :
    quadScaledHeight p n m z u = quadScaledHeight p n m a u := by
  apply le_antisymm
  · rcases quad_exit_cases (quadScale p z u) n m h with hv|hh
    · exact quad_exit_compare hv (by simp) (by simp [hu'])
    exact (quad_exit_compare (u := z) (t := z) hh (by simp [hz]) (by simp)).trans
      (quad_exit_compare he (by simp) (by simp [hu,hu']))
  rcases quad_exit_cases (quadScale p a u) n m h with hv|hh
  · exact quad_exit_compare hv (by simp) (by simp [hu'])
  exact quad_exit_compare hh (by simp [hz,ht]) (by simp)

end

end StationaryHorizon
