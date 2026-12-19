import ErgodicTheory.ProductMixing

open Filter Set MeasureTheory
open scoped Topology

namespace StationaryHorizon

variable {X I : Type*} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {l : Filter I} {T : I → X → X} {C : Set (Set X)}

def MixingAlong (μ : Measure X) (T : I → X → X) (l : Filter I) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun i => μ.real (A ∩ T i ⁻¹' B)) l (𝓝 (μ.real A * μ.real B))

/-- Extend a correlation limit from a generating family containing
the whole space, using the same domination on both coordinates. -/
theorem mixing_on_generators (ht : ∀ i, MeasurePreserving (T i) μ μ)
    (hgen : m = MeasurableSpace.generateFrom C) (hc : IsPiSystem C)
    (hu : univ ∈ C) (hm : ∀ A ∈ C, MeasurableSet A)
    (h : ∀ A ∈ C, ∀ B ∈ C,
      Tendsto (fun i => μ.real (A ∩ T i ⁻¹' B)) l (𝓝 (μ.real A * μ.real B))) :
    MixingAlong μ T l := by
  have extend (ν : I → Measure X) (hν : ∀ i, ν i ≤ μ) (D : Set X)
      (he : ∀ E ∈ C, Tendsto (fun i => (ν i).real E) l (𝓝 (μ.real D * μ.real E))) :
      ∀ E, MeasurableSet E → Tendsto (fun i => (ν i).real E) l (𝓝 (μ.real D * μ.real E)) := by
    have : IsFiniteMeasure ((μ D) • μ) := μ.smul_finite (measure_ne_top μ _)
    have hr (E : Set X) : ((μ D) • μ).real E = μ.real D * μ.real E := by
      rw [measureReal_ennreal_smul_apply]
      rfl
    simp_rw [← hr] at he ⊢
    exact ErgodicTheory.tendsto_on_pi μ ν _ l hν hgen hc (he _ hu) he
  intro A B ha hb
  let ρ := fun i => μ.restrict (T i ⁻¹' B)
  have hρ (i) (E) (he : MeasurableSet E) :
      (ρ i).real E = μ.real (E ∩ T i ⁻¹' B) := measureReal_restrict_apply he
  simp_rw [← hρ _ _ ha,mul_comm (μ.real A)]
  refine extend ρ (fun _ => Measure.restrict_le_self) B ?_ A ha
  intro D hd
  let ν := fun i => (μ.restrict D).map (T i)
  have hν (i) : ν i ≤ μ :=
    (Measure.map_mono Measure.restrict_le_self (ht i).measurable).trans_eq (ht i).map_eq
  have hv (i) (E) (he : MeasurableSet E) : (ν i).real E = μ.real (D ∩ T i ⁻¹' E) := by
    rw [Measure.real,Measure.map_apply (ht i).measurable he,
      Measure.restrict_apply ((ht i).measurable he),inter_comm]
    rfl
  simp_rw [hρ _ _ (hm D hd),← hv _ _ hb,mul_comm (μ.real B)]
  refine extend ν hν D ?_ B hb
  intro E he
  simp_rw [hv _ _ (hm E he)]
  exact h D hd E he

end StationaryHorizon
