module

public import StationaryHorizon.Scaling
public import PathLaws.Queues.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B Z : Ω → PinnedPath}

/-- Positive-temperature cut and product laws can use different representatives.
Graph uniqueness identifies the two pairs on a common probability-one event. -/
theorem burke_of_positive
    (productLaw : ∀ β : PositiveTemperature, ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, is_r β (B ω) (Z ω) (R ω) ∧ is_d β (B ω) (Z ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Z ω)) P P)
    (cutLaw : ∀ β : PositiveTemperature, ∃ (R D : Ω → PinnedPath) (Q : Ω → C(ℝ, ℝ)),
      (AEMeasurable R P ∧ AEMeasurable D P ∧ AEMeasurable Q P) ∧
      (∀ᵐ ω ∂P, is_r β (B ω) (Z ω) (R ω) ∧ is_d β (B ω) (Z ω) (D ω) ∧
        is_q β (B ω) (Z ω) (Q ω)) ∧
      ∀ y : ℝ, IndepFun
        (fun ω (x : Set.Iic y) => (R ω x - R ω y, D ω x - D ω y))
        (fun ω (t : Set.Ici y) => Q ω t) P) : Burke P B Z := by
  let β : ℕ → PositiveTemperature := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have ht : Tendsto (fun n => (β n).1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose R D Q hm hg hi using fun n => cutLaw (β n)
  have hd : ∀ᵐ ω ∂P, queue_domain (B ω) (Z ω) := by
    filter_upwards [hg 0] with ω hω
    obtain ⟨p, hp, _⟩ := hω.1
    have h := p.2.1
    rw [hp] at h
    exact h
  refine ⟨hd, transfer_product_law ht hg ?_, fun y =>
    transfer_cut ht hg hm y (fun n => hi n y)⟩
  intro n
  obtain ⟨r, d, hr, hl⟩ := productLaw (β n)
  refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm.trans hl
  filter_upwards [hd, hg n, hr] with ω h h₁ h₂
  have hu := queue_outputs_exists_unique_provider (β n) (B ω) (Z ω) h
  exact Prod.ext (hu.2.2.unique h₂.1 h₁.1) (hu.2.1.unique h₂.2 h₁.2.1)

end StationaryHorizon
