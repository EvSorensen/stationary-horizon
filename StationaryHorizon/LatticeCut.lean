import StationaryHorizon.GridForget

open Filter Topology

namespace StationaryHorizon

noncomputable section

def gridR (ω I : GridRow) (m : ℤ) := min (I m) (gridS ω I (m-1))

/-- Transform sites through m. The untouched inputs to the right stay
in the state, as does the sojourn time at the cut. -/
def latticeCut (m : ℤ) (p : GridState) : GridState :=
  (fun i => if i ≤ m then gridD p.2.2 p.1 i else p.1 i,
   gridS p.2.2 p.1 m,
   fun i => if i ≤ m then gridR p.2.2 p.1 i else p.2.2 i)

theorem grid_scan_last (p : GridState) (hs : GridStable p.2.2 p.1) (m : ℤ) :
    ∀ᶠ n in atTop, (gridScan p m n).1 m = gridD p.2.2 p.1 m ∧
      (gridScan p m n).2.2 m = gridR p.2.2 p.1 m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (grid_scan_forget p hs (m-1))
  filter_upwards [eventually_ge_atTop (N+1),grid_scan_forget p hs m] with n hn hj
  obtain _|n := n
  · omega
  obtain ⟨hi,hw⟩ := grid_scan_future p n (show m-1 < m by omega)
  have hh := hN n (by omega)
  rw [grid_scan_rec,hh] at hj
  simp only [gridScan,gridStep,Function.update_self,burkeMap,hi,hw,hh,gridD,gridR,← hj]
  rcases le_total (p.1 m) (gridS p.2.2 p.1 (m-1)) with h|h
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    exact ⟨by ring,trivial⟩
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    exact ⟨by ring,trivial⟩

theorem grid_scan_before (p : GridState) (hs : GridStable p.2.2 p.1) (i m : ℤ) (hi : i ≤ m) :
    ∀ᶠ n in atTop, (gridScan p m n).1 i = gridD p.2.2 p.1 i ∧
      (gridScan p m n).2.2 i = gridR p.2.2 p.1 i := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = i + d := ⟨(m-i).toNat,by omega⟩
  clear hi
  induction d with
  | zero => simpa using grid_scan_last p hs i
  | succ d ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    obtain _|n := n
    · omega
    have h : i ≠ i + (↑(d+1 : ℕ) : ℤ) := by omega
    simp only [gridScan,gridStep,Function.update_of_ne h,
      show i + (↑(d+1 : ℕ) : ℤ) - 1 = i+d by omega]
    exact hN n (by omega)

theorem grid_scan_tendsto (p : GridState) (hs : GridStable p.2.2 p.1) (m : ℤ) :
    Tendsto (gridScan p m) atTop (𝓝 (latticeCut m p)) := by
  have h (i : ℤ) : ∀ᶠ n in atTop, (gridScan p m n).1 i = (latticeCut m p).1 i ∧
      (gridScan p m n).2.2 i = (latticeCut m p).2.2 i := by
    by_cases hi : i ≤ m
    · simpa only [latticeCut,ite_eq_left hi] using grid_scan_before p hs i m hi
    · simp only [latticeCut,ite_eq_right hi]
      exact .of_forall fun n => grid_scan_future p n (lt_of_not_ge hi)
  change Tendsto (fun n => ((gridScan p m n).1,(gridScan p m n).2.1,(gridScan p m n).2.2))
    atTop (𝓝 ((latticeCut m p).1,(latticeCut m p).2.1,(latticeCut m p).2.2))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr fun i => ?_))
  · exact tendsto_const_nhds.congr' ((h i).mono fun _ hx => hx.1.symm)
  · exact tendsto_const_nhds.congr' ((grid_scan_forget p hs m).mono fun _ hx => hx.symm)
  · exact tendsto_const_nhds.congr' ((h i).mono fun _ hx => hx.2.symm)

end

end StationaryHorizon
