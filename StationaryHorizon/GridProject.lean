import StationaryHorizon.GridWinner
import StationaryHorizon.QuadStationary

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

/-- The winner starts strictly to the right of k for a horizontal
exit. A start at k itself gives a vertical exit. -/
theorem GridWinner.project {p : GridInput} {h : GridRow}
    (he : gridDiff h = p.2) (hr : GridRegular p.1 h)
    (k : ℤ) {n m : ℕ} {j : ℤ} (hn : 0 < n+m)
    (hw : GridWinner p.1 h n (k+m) j) :
    quadExit (quadrantInput k p) (decide (j ≤ k)) n m := by
  induction n generalizing m with
  | zero =>
    obtain ⟨w,q,_⟩ := hw
    have heq : j = k+m := by cases q; rfl
    rw [quadExit,decide_eq_false_iff_not]
    exact ⟨by omega,by omega⟩
  | succ n ih =>
    induction m with
    | zero =>
      rw [quadExit,decide_eq_true_eq]
      simpa using hw.left
    | succ m hj =>
      have hs : k + (↑(m+1 : ℕ) : ℤ) - 1 = k+m := by omega
      have hd := hw.predecessor hr
      rw [hs] at hd
      rw [quadExit,quad_value_eq p he hr,quad_value_eq p he hr]
      rcases hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact .inl ⟨by linarith only [h₁],ih (by omega) h₂⟩
      · exact .inr ⟨by linarith only [h₁],hj (by omega) h₂⟩

theorem grid_projection_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → GridInput} {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1)
    (hl : MeasurePreserving X P (gridInputLaw ρ)) (k : ℤ) (n m : ℕ)
    (hn : 0 < n+m) (v : Bool) {A : Set Ω}
    (hw : ∀ x ∈ A, ∃ h j, gridDiff h = (X x).2 ∧
      GridWinner (X x).1 h n (k+m) j ∧ decide (j ≤ k) = v) :
    P.real A ≤ (regionLaw ρ).real {p | quadExit p v n m} := by
  have hq := (quadrant_input_law hp ht k).comp hl
  rw [measureReal_def,measureReal_def,
    ← hq.measure_preimage (measurable_quadExit v n m).nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hl.quasiMeasurePreserving.ae (grid_regular_ae hp ht)] with x hr
  intro hx
  obtain ⟨h,j,he,hj,hv⟩ := hw x hx
  rw [← hv]
  exact hj.project he (hr h he) k hn

end StationaryHorizon
