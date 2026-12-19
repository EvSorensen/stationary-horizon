import StationaryHorizon.GridLayer

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

/-- One extra independent coordinate per row. It will be replaced by
the vertical boundary increment at that row. -/
abbrev GridStack := (ℕ → ℝ × GridRow) × GridRow
abbrev stackLaw (ρ : ℝ) :=
  (iidGrid ℕ ((expMeasure (1-ρ)).prod (expGrid 1))).prod (expGrid ρ)

def stackInput (p : GridStack) : GridInput := (fun j => (p.1 j).2,p.2)

def stackPast (k : ℤ) (p : GridStack) : ℕ → GridStack
  | 0 => p
  | n+1 => gridApply (n+1) (Prod.swap ∘ latticeCut k ∘ Prod.swap) (stackPast k p n)

theorem stack_input_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) :
    MeasurePreserving stackInput (stackLaw ρ) (gridInputLaw ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have h : MeasurePreserving (fun w : ℕ → ℝ × GridRow => fun j => (w j).2)
      (iidGrid ℕ ((expMeasure (1-ρ)).prod (expGrid 1))) (iidGrid ℕ (expGrid 1)) := by
    refine ⟨Measurable.of_eval fun j => (measurable_pi_apply j).snd,?_⟩
    unfold iidGrid
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    exact congrArg Measure.infinitePi (funext fun _ => measurePreserving_snd.map_eq)
  exact h.prod (MeasurePreserving.id _)

theorem stack_past_law {ρ : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (k : ℤ) (n : ℕ) :
    MeasurePreserving (fun p => stackPast k p n) (stackLaw ρ) (stackLaw ρ) := by
  have := isProbabilityMeasure_expMeasure hp
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have hl : MeasurePreserving (latticeCut k) (gridStateLaw ρ 1) (gridStateLaw ρ 1) :=
    (exp_burke_cut hp ht k).comp (grid_rows_law hp ht)
  have hu := Measure.measurePreserving_swap.comp (hl.comp Measure.measurePreserving_swap)
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (grid_apply_law (n+1) hu).comp ih

theorem stack_future (k : ℤ) (p : GridStack) {n j : ℕ} (hj : n < j) :
    (stackPast k p n).1 j = p.1 j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stackPast,gridApply,Function.update_of_ne hj.ne']
    exact ih (by omega)

theorem gridS_past {k m : ℤ} {F G : GridRow} (h : ∀ i ≤ k, F i = G i)
    (hm : m ≤ k) (W : GridRow) : gridS W F m = gridS W G m := by
  have he (j : ℤ) : ∑ i ∈ Finset.Ioc j m, F i = ∑ i ∈ Finset.Ioc j m, G i :=
    Finset.sum_congr rfl fun i hi => h _ ((Finset.mem_Ioc.mp hi).2.trans hm)
  simp only [gridS,sojournScores,he]

theorem stack_left (k : ℤ) (p : GridStack) (n : ℕ) (i : ℤ) (hi : i ≤ k) :
    (stackPast k p n).2 i = (gridLayer (stackInput p) n).2 i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [stackPast,gridLayer,gridApply,Function.comp_apply,Prod.swap_prod_mk,
      latticeCut,gridTransform,ite_eq_left hi,gridD,
      stack_future k p (show n < n+1 by omega),grid_layer_future _ n (n+1) (by omega)]
    rw [ih i hi,gridS_past ih hi,gridS_past ih (show i-1 ≤ k by omega)]
    rfl

end

end StationaryHorizon
