import StationaryHorizon.RecordCoordinates

open MeasureTheory Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

abbrev FourW := Quad WienerPath

def cellTrial (n : ℕ) (j : Bool) : Set (FourW × FourW) :=
  {p | ∃ t : Icc (0:ℝ≥0) 1, ∀ v : ℝ≥0, v ≤ n →
    p.1.1.1 v - p.1.1.2 v ≤ p.2.1.2 t - p.2.1.1 t ∧
    -p.1.1.2 v - pickLine j p.1.2 v ≤ p.2.1.2 t + pickLine j p.2.2 t ∧
    p.2.1.1 (1+v) + p.2.2.1 (1+v) ≤ p.2.1.1 t + p.2.2.1 t}

theorem compact_witness_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (P : X → Y → Prop)
    (h : IsClosed {p : X × Y | P p.1 p.2}) : IsClosed {x | ∃ y, P x y} := by
  have he : {x | ∃ y, P x y} = Prod.fst '' {p : X × Y | P p.1 p.2} := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩,by rintro ⟨⟨x,y⟩,hp,rfl⟩; exact ⟨y,hp⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

theorem cellTrial_measurable (n : ℕ) (j : Bool) : MeasurableSet (cellTrial n j) := by
  apply IsClosed.measurableSet
  unfold cellTrial
  apply compact_witness_closed
  have hj : Continuous (pickLine (α := WienerPath) j) := by
    cases j
    · exact continuous_fst
    · exact continuous_snd
  simp only [ofPred_forall,ofPred_and]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro _
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

def trialMap (p : FourW × FourW × FourW) := (p.2.1,quadRestart (p.1,p.2.2))

theorem trialMap_law : MeasurePreserving trialMap
    ((quadLaw wiener).prod ((quadLaw wiener).prod (quadLaw wiener)))
    ((quadLaw wiener).prod (quadLaw wiener)) := by
  let μ := quadLaw wiener
  have k := measurePreserving_prodAssoc μ μ μ
  have tr := k.comp (((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod
    (MeasurePreserving.id μ)).comp k.symm)
  exact ((MeasurePreserving.id μ).prod quadRestart_law).comp tr

end
end StationaryHorizon
