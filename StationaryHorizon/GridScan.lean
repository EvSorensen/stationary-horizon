import StationaryHorizon.GridApply
import StationaryHorizon.GridCellRates
import StationaryHorizon.LatticeQueue

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

abbrev GridState := GridRow × ℝ × GridRow

def gridStep (m : ℤ) (p : GridState) : GridState :=
  let q := burkeMap (p.1 m,p.2.1,p.2.2 m)
  (Function.update p.1 m q.1,q.2.1,Function.update p.2.2 m q.2.2)

abbrev expGrid (r : ℝ) := iidGrid ℤ (expMeasure r)

abbrev gridStateLaw (ρ τ : ℝ) :=
  (expGrid ρ).prod ((expMeasure (τ-ρ)).prod (expGrid τ))

theorem grid_step_law {ρ τ : ℝ} (hp : 0 < ρ) (ht : ρ < τ) (m : ℤ) :
    MeasurePreserving (gridStep m) (gridStateLaw ρ τ) (gridStateLaw ρ τ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (hp.trans ht)
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  let μ := expMeasure ρ
  let ν := expMeasure (τ-ρ)
  let π := expMeasure τ
  have h := (rotate_grid_law μ ν π).comp
    ((grid_cell_law hp ht).comp (unrotate_grid_law μ ν π))
  have h' := (unrotate_grid_law μ ν (expGrid τ)).comp
    ((grid_apply_law m h).comp (rotate_grid_law μ ν (expGrid τ)))
  exact grid_apply_law m h'

/-- Start just before the n sites ending at m. At each visit replace
an interarrival and a service by the departure and residual service. -/
def gridScan (p : GridState) (m : ℤ) : ℕ → GridState
  | 0 => p
  | n+1 => gridStep m (gridScan p (m-1) n)

theorem grid_scan_law {ρ τ : ℝ} (hp : 0 < ρ) (ht : ρ < τ) (m : ℤ) (n : ℕ) :
    MeasurePreserving (fun p => gridScan p m n) (gridStateLaw ρ τ) (gridStateLaw ρ τ) := by
  induction n generalizing m with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (grid_step_law hp ht m).comp (ih (m-1))

theorem grid_scan_future (p : GridState) (n : ℕ) {m j : ℤ} (h : m < j) :
    (gridScan p m n).1 j = p.1 j ∧ (gridScan p m n).2.2 j = p.2.2 j := by
  induction n generalizing m with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [gridScan,gridStep,Function.update_of_ne h.ne']
    exact ih (by omega)

theorem grid_scan_rec (p : GridState) (m : ℤ) (n : ℕ) :
    (gridScan p m (n+1)).2.1 =
      p.2.2 m + max ((gridScan p (m-1) n).2.1 - p.1 m) 0 := by
  obtain ⟨hi,hw⟩ := grid_scan_future p n (show m-1 < m by omega)
  simp only [gridScan,gridStep,burkeMap,hi,hw]

end

end StationaryHorizon
