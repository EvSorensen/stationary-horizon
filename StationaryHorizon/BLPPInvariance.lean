module

public import StationaryHorizon.Iteration

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {n : ℕ} {μ : Fin n → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
  {a : Fin n → ℝ}

/-- Simultaneous left slopes of the finite profile law. -/
theorem profileLaw_slopes (ha : StrictMono a)
    (hp : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (a i)) :
    ∀ᵐ p : Fin n → PinnedPath ∂profileLaw μ, ∀ i, has_left_slope (p i) (a i) := by
  have hs : ∀ᵐ p : Fin n → PinnedPath ∂Measure.pi μ, ∀ i, has_left_slope (p i) (a i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (KPZHorizon.brownian_left_slope (μ i) _ _ (hp i))
  have hset : MeasurableSet {p : Fin n → PinnedPath | ∀ i, has_left_slope (p i) (a i)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable (fun p : Fin n → PinnedPath => (p i, a i)) :=
      (measurable_pi_apply i).prodMk measurable_const
    exact measurableSet_has_left_slope_provider.preimage hm
  exact (ae_map_iff (measurable_horizon n).aemeasurable hset).mpr
    (hs.mono fun p h => (horizon_order ha h).1)

/-- Dissertation Lemma 3.3.2 in pinned product path space. The driver
sequence begins immediately above the boundary level. At every layer the
same joint profile law has a realization equal simultaneously at all spatial
points to the recentered variational height. -/
theorem blpp_invariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hp : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 1 (a i))
    (hρ : is_two_sided_brownian_with_drift Subtype.val ρ 1 0)
    {B : ℕ → Ω → PinnedPath} {G : Ω → Fin n → PinnedPath}
    (hB : ∀ j, HasLaw (B j) ρ P) (hG : HasLaw G (profileLaw μ) P)
    (hi : iIndepFun B P) (hg : IndepFun (fun ω j => B j ω) G P) (k : ℕ) :
    ∃ U : Ω → Fin n → PinnedPath, HasLaw U (profileLaw μ) P ∧
      ∀ᵐ ω ∂P, ∀ i y, U ω i y = height (fun j => B j ω) (G ω i) k y -
        height (fun j => B j ω) (G ω i) k 0 := by
  refine ⟨_, runLines_law (brownian_profile_preserving ha hpos hρ hp) hB hG hi hg k, ?_⟩
  have hs : ∀ᵐ ω ∂P, ∀ i, has_left_slope (G ω i) (a i) := by
    refine ae_of_ae_map hG.aemeasurable (p := fun p => ∀ i, has_left_slope (p i) (a i)) ?_
    rw [hG.map_eq]
    exact profileLaw_slopes ha hp
  have ht : ∀ᵐ ω ∂P, ∀ j, has_left_slope (B j ω) 0 := by
    refine ae_all_iff.mpr fun j => ?_
    refine ae_of_ae_map (hB j).aemeasurable (p := fun p => has_left_slope p 0) ?_
    rw [(hB j).map_eq]
    exact KPZHorizon.brownian_left_slope ρ _ _ hρ
  filter_upwards [hs, ht] with ω hs' ht'
  intro i y
  rw [runLines_profile (fun j => B j ω) (G ω) k i]
  exact ((blpp_recursion (B := fun j => B j ω) (f := G ω i) ht' (hs' i) (hpos i) k).2 y).2.symm

end StationaryHorizon

