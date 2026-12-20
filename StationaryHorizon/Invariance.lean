module

public import StationaryHorizon.Brownian
public import StationaryHorizon.Product
public import KPZHorizon.FiniteLawAux

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ}

def profileLaw (μ : Fin n → Measure PinnedPath) :=
  (Measure.pi μ).map (horizon n)

instance (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (profileLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_horizon n).aemeasurable).mpr inferInstance

/-- Simultaneous departure through a common fresh line. -/
def update (q : PinnedPath × (Fin n → PinnedPath)) (i : Fin n) :=
  (queue (q.1, q.2 i)).2

theorem measurable_update : Measurable (update (n := n)) :=
  Measurable.of_eval fun i => (measurable_queue.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).snd

theorem profile_preserving {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    {μ : Fin n → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    {a : Fin n → ℝ} {b : ℝ} (ha : StrictMono a) (hb : ∀ i, b < a i)
    (hB : ∀ᵐ B : PinnedPath ∂ρ, has_left_slope B b)
    (hp : ∀ i, ∀ᵐ p : PinnedPath ∂μ i, has_left_slope p (a i))
    (h : ∀ i, MeasurePreserving queue (ρ.prod (μ i)) (ρ.prod (μ i))) :
    MeasurePreserving update (ρ.prod (profileLaw μ)) (profileLaw μ) := by
  have hh : MeasurePreserving (horizon n) (Measure.pi μ) (profileLaw μ) :=
    ⟨measurable_horizon n, rfl⟩
  have hinput := (MeasurePreserving.id ρ).prod hh
  have hout := hh.comp (multiline_preserving n ρ μ h)
  have hsl : ∀ᵐ p : Fin n → PinnedPath ∂Measure.pi μ, ∀ i, has_left_slope (p i) (a i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hp i)
  refine ⟨measurable_update, ?_⟩
  rw [← hinput.map_eq, Measure.map_map measurable_update hinput.measurable]
  refine (Measure.map_congr ?_).trans hout.map_eq
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hB,
    measurePreserving_snd.quasiMeasurePreserving.ae hsl] with p h₁ h₂
  exact (intertwining ha hb h₂ h₁).symm

/-- One-line invariance with unit diffusion and an arbitrary common driver
drift below all the profile drifts. Take b = 0 in the BLPP application. -/
theorem brownian_profile_preserving {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    {μ : Fin n → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    {a : Fin n → ℝ} {b : ℝ} (ha : StrictMono a) (hb : ∀ i, b < a i)
    (hB : is_two_sided_brownian_with_drift Subtype.val ρ 1 b)
    (hp : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (a i)) :
    MeasurePreserving update (ρ.prod (profileLaw μ)) (profileLaw μ) := by
  refine profile_preserving ha hb (KPZHorizon.brownian_left_slope ρ _ _ hB)
    (fun i => KPZHorizon.brownian_left_slope (μ i) _ _ (hp i)) ?_
  intro i
  have h₁ : MeasurePreserving Prod.fst (ρ.prod (μ i)) ρ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (ρ.prod (μ i)) (μ i) := measurePreserving_snd
  have hi : IndepFun Prod.fst Prod.snd (ρ.prod (μ i)) := indepFun_prod measurable_id measurable_id
  have h := brownian_burke (B := Prod.fst) (Z := Prod.snd) (hb i)
    ((KPZHorizon.brownian_map_iff (ρ.prod (μ i)) Prod.fst measurable_fst Subtype.val
      measurable_subtype_coe 1 b).mp (by rw [h₁.map_eq]; exact hB))
    ((KPZHorizon.brownian_map_iff (ρ.prod (μ i)) Prod.snd measurable_snd Subtype.val
      measurable_subtype_coe 1 (a i)).mp (by rw [h₂.map_eq]; exact hp i)) hi
  simpa only [h₁.map_eq, h₂.map_eq] using h.preserving hi

end
end StationaryHorizon

