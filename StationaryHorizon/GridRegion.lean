import StationaryHorizon.GridStack

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

abbrev GridRegion := (ℕ → ℝ × (ℕ → ℝ)) × (ℕ → ℝ)
abbrev regionLaw (ρ : ℝ) :=
  (iidGrid ℕ ((expMeasure (1-ρ)).prod (iidGrid ℕ (expMeasure 1)))).prod
    (iidGrid ℕ (expMeasure ρ))

def gridRight (k : ℤ) (F : GridRow) (j : ℕ) := F (k+j+1)

def stackRegion (k : ℤ) (p : GridStack) : GridRegion :=
  (fun n => ((p.1 (n+1)).1, gridRight k (p.1 (n+1)).2),gridRight k p.2)

theorem grid_pick_law {α β X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : α → β} (hf : Function.Injective f) :
    MeasurePreserving (fun w : β → X => fun j => w (f j)) (iidGrid β μ) (iidGrid α μ) :=
  ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : β => μ) hf⟩

theorem grid_right_law {r : ℝ} (hr : 0 < r) (k : ℤ) :
    MeasurePreserving (gridRight k) (expGrid r) (iidGrid ℕ (expMeasure r)) := by
  have := isProbabilityMeasure_expMeasure hr
  exact grid_pick_law (expMeasure r) (f := fun j : ℕ => k+j+1)
    (by intro i j h; change k+i+1 = k+j+1 at h; omega)

theorem stack_region_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (k : ℤ) :
    MeasurePreserving (stackRegion k) (stackLaw ρ) (regionLaw ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  let M := (expMeasure (1-ρ)).prod (expGrid 1)
  let Q := (expMeasure (1-ρ)).prod (iidGrid ℕ (expMeasure 1))
  let f (p : ℝ × GridRow) := (p.1,gridRight k p.2)
  have hf : MeasurePreserving f M Q :=
    (MeasurePreserving.id _).prod (grid_right_law one_pos k)
  have hg : MeasurePreserving (fun w : ℕ → ℝ × GridRow => fun j => f (w j))
      (iidGrid ℕ M) (iidGrid ℕ Q) := by
    refine ⟨Measurable.of_eval fun j => hf.measurable.comp (measurable_pi_apply j),?_⟩
    unfold iidGrid
    rw [Measure.infinitePi_map_pi _ (fun _ => hf.measurable)]
    exact congrArg Measure.infinitePi (funext fun _ => hf.map_eq)
  exact (hg.comp (grid_pick_law M Nat.succ_injective)).prod (grid_right_law hp k)

end

end StationaryHorizon
