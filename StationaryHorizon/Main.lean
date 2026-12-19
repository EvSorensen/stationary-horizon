import StationaryHorizon.UniqueLaw
import StationaryHorizon.LandscapeBound
import StationaryHorizon.Markov

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}

theorem landscape_regular (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, RegularLandscape g := by
  obtain ⟨C,_,hc⟩ := landscape_parabolic_bound hp
  obtain ⟨σ,hσ,h⟩ := hp
  have hi : HasLaw id P.toMeasure P.toMeasure := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  filter_upwards [landscape_metric h,landscape_quadrangle hσ h hi,hc] with g hm ho hb
  exact ⟨hm,ho,C g,hb⟩

theorem landscape_bound_ae (hp : IsDirectedLandscapeLaw P) (hl : HasLaw L P.toMeasure Q) :
    ∀ᵐ ω ∂Q, ∃ C, GlobalParabolicBound (landscapeValue (L ω)) C := by
  refine ae_of_ae_map hl.aemeasurable (p := fun g => ∃ C, GlobalParabolicBound (landscapeValue g) C) ?_
  rw [hl.map_eq]
  exact (landscape_regular hp).mono fun _ h => h.bound

variable [IsProbabilityMeasure Q] {G : Ω → ℝ → PinnedPath} {k : ℕ}
    {F : Ω → UCVector k} {d : Fin k → ℝ}

/-- Theorem 2.1. The initial profiles may depend arbitrarily on the
landscape and horizon. Directions need not be ordered or distinct. -/
theorem stationary_horizon (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (ha : HorizonLaws Q G)
    (hi : IndepFun (forwardSheets ∘ L) G Q)
    (hmf : Measurable F)
    (hf : ∀ᵐ ω ∂Q, ∀ i, PrescribedDrift ((F ω).val i) (d i)) :
    (∀ t : ℝ, 0 < t → ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun r => (G ω r).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ r x, (Y ω).val r x = horizonFlow (landscapeValue ∘ L) G ω t r x -
        horizonFlow (landscapeValue ∘ L) G ω t r 0) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun t => Q {ω | ∀ i, ∀ x ∈ Icc (-a) a,
      centeredEvolution (L ω) (F ω) t i x = horizonFlow (landscapeValue ∘ L) G ω t (d i) x -
        horizonFlow (landscapeValue ∘ L) G ω t (d i) 0}) atTop (𝓝 1)) ∧
    ∃ X U, ∃ V : Ω → UCVector k, EvolutionVersions Q L F X U ∧ Measurable V ∧
      (∀ᵐ ω ∂Q, ∀ i x, (V ω).val i x = (G ω (d i) x : EReal)) ∧
      TendstoInDistribution X atTop (fun ω i => (G ω (d i)).val) (fun _ => Q) Q ∧
      TendstoInDistribution U atTop V (fun _ => Q) Q ∧
      (∀ᵐ ω ∂Q, ∀ i, PrescribedDrift ((V ω).val i) (d i)) ∧ InvariantUC Q L V ∧
      (InvariantUC Q L F → Q.map F = Q.map V) := by
  have hb := landscape_bound_ae hp hl
  obtain ⟨ha',X,U,V,hX,hV,he,h₁,h₂,hu⟩ := landscape_attraction hp hl hm hg hd ha hi hb hmf hf
  obtain ⟨hv,hs⟩ := horizon_invariant_UC hp hl hm hg hd ha hi hb hV he
  refine ⟨?_,ha',X,U,V,hX,hV,he,h₁,h₂,hv,hs,hu⟩
  obtain ⟨σ,hσ,h⟩ := hp
  exact landscape_invariance hσ h hl hm hg hd ha hi

end
end StationaryHorizon
