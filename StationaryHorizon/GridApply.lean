import StationaryHorizon.GridCoordinate

open MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {π : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

def gridApply {ι : Type*} [DecidableEq ι] (k : ι) (f : X × Y → X × Y)
    (p : (ι → X) × Y) : (ι → X) × Y :=
  let q := f (p.1 k,p.2)
  (Function.update p.1 k q.1,q.2)

/-- A preserving map of a site and an independent state can act on a
single coordinate of a two-sided independent sequence. -/
theorem grid_apply_law {ι : Type*} [DecidableEq ι] (k : ι) {f : X × Y → X × Y}
    (hf : MeasurePreserving f (μ.prod ν) (μ.prod ν)) :
    MeasurePreserving (gridApply k f) ((iidGrid ι μ).prod ν) ((iidGrid ι μ).prod ν) := by
  let M := iidGrid (GridRest k) μ
  have ha := measurePreserving_prodAssoc M μ ν
  have hi := ha.comp ((grid_split_law μ k).prod (MeasurePreserving.id ν))
  have ho := ((grid_join_law μ k).prod (MeasurePreserving.id ν)).comp ha.symm
  have hp := ho.comp (((MeasurePreserving.id M).prod hf).comp hi)
  convert hp using 1
  funext p
  apply Prod.ext
  · funext j
    change Function.update p.1 k (f (p.1 k,p.2)).1 j =
      gridJoin k ((gridSplit k p.1).1,(f (p.1 k,p.2)).1) j
    by_cases h : j = k <;> simp [gridJoin,gridSplit,h]
  · rfl

def rotateGrid (p : X × Y × Z) : Z × X × Y := (p.2.2,p.1,p.2.1)
def unrotateGrid (p : Z × X × Y) : X × Y × Z := (p.2.1,p.2.2,p.1)

theorem rotate_grid_law (μ : Measure X) (ν : Measure Y) (π : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π] :
    MeasurePreserving rotateGrid (μ.prod (ν.prod π)) (π.prod (μ.prod ν)) :=
  Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ ν π).symm

theorem unrotate_grid_law (μ : Measure X) (ν : Measure Y) (π : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π] :
    MeasurePreserving unrotateGrid (π.prod (μ.prod ν)) (μ.prod (ν.prod π)) :=
  (measurePreserving_prodAssoc μ ν π).comp Measure.measurePreserving_swap

end

end StationaryHorizon
