import StationaryHorizon.TallBoundary
import StationaryHorizon.QuadValue

open MeasureTheory ProbabilityTheory Set Real

namespace StationaryHorizon

theorem horizontal_cap {p : GridRegion} {n m : ℕ}
    (hb : ∀ i < m, p.2 i ≤ 4) (hw : ∀ j < n, ∀ i < m, (p.1 j).2 i ≤ 4)
    (he : quadExit p false n m) :
    quadValue p n m ≤ 4*((n:ℝ)+m) := by
  induction n generalizing m with
  | zero =>
    rw [quadValue]
    apply le_trans (Finset.sum_le_sum (g := fun _ => (4:ℝ))
      (fun i hi => hb i (Finset.mem_range.mp hi)))
    simp [mul_comm]
  | succ n ih =>
    induction m with
    | zero => simp [quadExit] at he
    | succ m hj =>
      have hu := hw n (by omega) m (by omega)
      rw [quadValue]
      rw [quadExit] at he
      rcases he with ⟨hl,ht⟩|⟨hl,ht⟩
      · rw [max_eq_left hl]
        have hg := ih hb (fun j h => hw j (by omega)) ht
        push_cast at *
        linarith only [hu,hg]
      · rw [max_eq_right hl]
        have hg := hj (fun i h => hb i (by omega))
          (fun j h i hi => hw j h i (by omega)) ht
        push_cast at *
        linarith only [hu,hg]

theorem tall_vertical {p : GridRegion} {n m : ℕ} (hn : 0 < n)
    (hp : p ∈ tallBoundary n m) : quadExit p true n m := by
  let t := 4*((n:ℝ)+m)
  have hv (j : ℕ) (hj : j < n) : t < (p.1 j).1 :=
    (hp.1 j (Finset.mem_range.mpr hj)).1
  have hw (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < m) : (p.1 j).2 i ∈ Icc (0:ℝ) 4 :=
    (hp.1 j (Finset.mem_range.mpr hj)).2 i (Finset.mem_range.mpr hi)
  have hs : t < quadValue p n 0 := by
    have he : quadValue p n 0 = ∑ j ∈ Finset.range n, (p.1 j).1 := by
      cases n with
      | zero => omega
      | succ n => rw [quadValue]
    rw [he]
    apply lt_of_lt_of_le (hv 0 hn)
    refine Finset.single_le_sum (f := fun j => (p.1 j).1) ?_ (Finset.mem_range.mpr hn)
    intro j hj
    exact (show 0 ≤ t by unfold t; positivity).trans (hv j (Finset.mem_range.mp hj)).le
  have hl (i : ℕ) (hi : i ≤ m) : t < quadValue p n i := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      have hh := ih (by omega)
      obtain _|n := n
      · omega
      rw [quadValue]
      exact hh.trans_le ((le_max_right _ _).trans
        (le_add_of_nonneg_left (hw n (by omega) i hi).1))
  rcases quad_exit_cases p n m (by omega) with h|h
  · exact h
  exact ((hl m le_rfl).not_ge (horizontal_cap
    (fun i hi => (hp.2 i (Finset.mem_range.mpr hi)).2)
    (fun j hj i hi => (hw j hj i hi).2) h)).elim

theorem vertical_lower_bound (n m : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (exp (-(2*(n:ℝ)^2 + (3*n+1)*m))) ≤
      regionLaw (1/2) {p | quadExit p true n m} :=
  (tall_boundary_mass n m).trans (measure_mono fun _ => tall_vertical hn)

end StationaryHorizon
