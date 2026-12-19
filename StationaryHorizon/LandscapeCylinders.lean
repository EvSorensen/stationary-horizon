import StationaryHorizon.Flip
import StationaryHorizon.MixingAlong

open Set MeasureTheory

namespace StationaryHorizon

noncomputable section

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

def observeField (I : Finset LandscapeDomain) (g : LandscapeField) : I → ℝ := fun i => g i.val

theorem measurable_observeField (I : Finset LandscapeDomain) : Measurable (observeField I) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val

def landscapeCylinders : Set (Set LandscapeField) :=
  {A | ∃ (I : Finset LandscapeDomain) (B : Set (I → ℝ)), MeasurableSet B ∧ A = observeField I ⁻¹' B}

theorem landscapeCylinders_measurable (A) (ha : A ∈ landscapeCylinders) : MeasurableSet A := by
  obtain ⟨I,B,hB,rfl⟩ := ha
  exact measurable_observeField I hB

theorem landscapeCylinders_univ : univ ∈ landscapeCylinders :=
  ⟨∅,univ,MeasurableSet.univ,rfl⟩

theorem landscapeCylinders_pi : IsPiSystem landscapeCylinders := by
  classical
  rintro _ ⟨I,A,ha,rfl⟩ _ ⟨J,B,hb,rfl⟩ _
  let K := I ∪ J
  let f := fun w : K → ℝ => fun i : I => w ⟨i.val,Finset.mem_union_left J i.property⟩
  let g := fun w : K → ℝ => fun i : J => w ⟨i.val,Finset.mem_union_right I i.property⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ⟨K,f ⁻¹' A ∩ g ⁻¹' B,(hf ha).inter (hg hb),rfl⟩

theorem landscapeCylinders_generate :
    (inferInstance : MeasurableSpace LandscapeField) =
      MeasurableSpace.generateFrom landscapeCylinders := by
  classical
  apply le_antisymm _ (MeasurableSpace.generateFrom_le landscapeCylinders_measurable)
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  apply iSup_le
  intro p A hA
  obtain ⟨B,hB,rfl⟩ := hA
  apply MeasurableSpace.measurableSet_generateFrom
  let I := ({p} : Finset LandscapeDomain)
  let i : I := ⟨p,Finset.mem_singleton_self _⟩
  exact ⟨I,(fun w : I → ℝ => w i) ⁻¹' B,measurable_pi_apply i hB,rfl⟩

end
end StationaryHorizon
