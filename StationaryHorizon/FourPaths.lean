import StationaryHorizon.PairRestart

open MeasureTheory MeasureTheory.Measure

namespace StationaryHorizon

noncomputable section

abbrev Quad (α : Type) := (α × α) × (α × α)
abbrev quadLaw {α : Type} [MeasurableSpace α] (μ : Measure α) :=
  (μ.prod μ).prod (μ.prod μ)

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

def crossSwap (p : (A × B) × (C × D)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem crossSwap_law (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure δ] :
    MeasurePreserving crossSwap ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h := measurePreserving_prodAssoc α β (γ.prod δ)
  have k := measurePreserving_prodAssoc β γ δ
  have htr := (measurePreserving_prodAssoc γ β δ).comp
    (((measurePreserving_swap (μ := β) (ν := γ)).prod (MeasurePreserving.id δ)).comp k.symm)
  exact (measurePreserving_prodAssoc α γ (β.prod δ)).symm.comp
    (((MeasurePreserving.id α).prod htr).comp h)

def quadMap (f : A → B) : Quad A → Quad B := Prod.map (Prod.map f f) (Prod.map f f)

theorem quadMap_law {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → B} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (quadMap f) (quadLaw μ) (quadLaw ν) :=
  (hf.prod hf).prod (hf.prod hf)

def splitQuad (p : Quad (A × B)) : Quad A × Quad B := crossSwap (crossSwap p.1,crossSwap p.2)

theorem splitQuad_law (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving splitQuad (quadLaw (μ.prod ν)) ((quadLaw μ).prod (quadLaw ν)) := by
  have h := crossSwap_law μ ν μ ν
  exact (crossSwap_law _ _ _ _).comp (h.prod h)

def quadRestart (p : Quad WienerPath × Quad WienerPath) : Quad WienerPath :=
  (pairRestart 1 p.1.1 p.2.1,pairRestart 1 p.1.2 p.2.2)

theorem quadRestart_law : MeasurePreserving quadRestart
    ((quadLaw wiener).prod (quadLaw wiener)) (quadLaw wiener) :=
  ((pairRestart_law 1).prod (pairRestart_law 1)).comp
    (crossSwap_law doubleWiener doubleWiener doubleWiener doubleWiener)

end
end StationaryHorizon
