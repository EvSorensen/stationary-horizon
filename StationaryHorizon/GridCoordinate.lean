import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

open MeasureTheory ProbabilityTheory Set

namespace StationaryHorizon

noncomputable section

variable {ι X : Type*} [MeasurableSpace X] [DecidableEq ι]

abbrev iidGrid (ι : Type*) (μ : Measure X) :=
  Measure.infinitePi (fun _ : ι => μ)

abbrev GridRest (k : ι) := {j : ι // j ≠ k}

def gridSplit (k : ι) (w : ι → X) : (GridRest k → X) × X :=
  (fun j => w j.val,w k)

def gridJoin (k : ι) (w : (GridRest k → X) × X) (j : ι) : X :=
  if h : j = k then w.2 else w.1 ⟨j,h⟩

theorem grid_split_law (μ : Measure X) [IsProbabilityMeasure μ] (k : ι) :
    MeasurePreserving (gridSplit k) (iidGrid ι μ) ((iidGrid (GridRest k) μ).prod μ) := by
  have hm : Measurable (fun w : ι → X => fun j : GridRest k => w j.val) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hk := measurePreserving_eval_infinitePi (fun _ : ι => μ) k
  have hi : IndepFun (fun w : ι → X => w k)
      (fun w => fun j : GridRest k => w j.val) (iidGrid ι μ) := by
    refine IndepFun.indepFun_process (Y := fun j : GridRest k => fun w : ι → X => w j.val)
      (measurable_pi_apply k) (fun _ => measurable_pi_apply _) ?_
    intro s
    let T : Finset ι := s.image Subtype.val
    have hd : Disjoint ({k} : Finset ι) T := by
      rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact j.2 hj
    have hi := iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => id)
      (fun _ => measurable_id)
    let f (j : s) : T := ⟨j.val.val,Finset.mem_image_of_mem _ j.2⟩
    exact (hi.indepFun_finset {k} T hd (fun j => measurable_pi_apply j)).comp
      (measurable_pi_apply (⟨k,Finset.mem_singleton_self _⟩ : ({k} : Finset ι)))
      (Measurable.of_eval fun j => measurable_pi_apply (f j))
  refine ⟨hm.prodMk hk.measurable,?_⟩
  have hr : (iidGrid ι μ).map (fun w => fun j : GridRest k => w j.val) =
      iidGrid (GridRest k) μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ)
      (show Function.Injective (fun j : GridRest k => j.val) from Subtype.val_injective)
  exact (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable
    hk.measurable.aemeasurable).mp hi.symm |>.trans (by rw [hr,hk.map_eq])

theorem grid_join_law (μ : Measure X) [IsProbabilityMeasure μ] (k : ι) :
    MeasurePreserving (gridJoin k) ((iidGrid (GridRest k) μ).prod μ) (iidGrid ι μ) := by
  have hm : Measurable (gridJoin (X := X) k) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = k
    · simp only [gridJoin,dite_eq_left h]
      exact measurable_snd
    · simp only [gridJoin,dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_fst
  have hi := grid_split_law μ k
  refine ⟨hm,?_⟩
  rw [← hi.map_eq,Measure.map_map hm hi.measurable]
  have he : gridJoin k ∘ gridSplit (X := X) k = id := by
    funext w j
    by_cases h : j = k <;> simp [gridJoin,gridSplit,h]
  rw [he,Measure.map_id]

end

end StationaryHorizon
