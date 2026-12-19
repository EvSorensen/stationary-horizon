import StationaryHorizon.Attractiveness
import StationaryHorizon.WindowLaw

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {L : Ω → ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {d : Fin k → ℝ} {F : Ω → Fin k → ℝ → EReal}


/-- The path-space conclusion of Theorem 2.1 for any measurable version X
of the recentered evolution. Initial data may take the value minus infinity. -/
theorem HorizonLaws.path_convergence (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (hl : ∀ᵐ ω ∂P, SliceContinuous (L ω) 0 ∧ Quadrangle (L ω) ∧
      ∃ C, GlobalParabolicBound (L ω) C)
    (hs : ∀ t : ℝ, 0 < t → ∃ Y : Ω → CadlagPath C(ℝ, ℝ),
      IdentDistrib Y (fun ω => ⟨fun u => (G ω u).val, hd ω⟩) P P ∧
      ∀ᵐ ω ∂P, ∀ u x, (Y ω).val u x =
        horizonFlow L G ω t u x - horizonFlow L G ω t u 0)
    (hf : ∀ᵐ ω ∂P, ∀ i, IsUC (F ω i) ∧ PrescribedDrift (F ω i) (d i))
    {X : ℝ → Ω → Fin k → C(ℝ, ℝ)} (hx : ∀ t, AEMeasurable (X t) P)
    (he : ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P, ∀ i x, X t ω i x =
      evolve (L ω) (F ω i) 0 t x - evolve (L ω) (F ω i) 0 t 0) :
    TendstoInDistribution X atTop (fun ω i => (G ω (d i)).val) (fun _ => P) P := by
  classical
  let evalD : CadlagPath C(ℝ, ℝ) → Fin k → C(ℝ, ℝ) := fun p i => p.val (d i)
  have hmD : Measurable evalD := Measurable.of_eval fun i => measurable_eval (d i)
  let Y := fun t => if ht : 0 < t then evalD ∘ (hs t ht).choose else fun ω i => (G ω (d i)).val
  apply weak_limit_of_local_agreement (Y := Y) hx
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Y,dite_eq_left ht]
    exact (hs t ht).choose_spec.1.comp hmD
  intro a ha
  apply (h.attractiveness hm hd hl hs hf ha).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply measure_congr
  filter_upwards [he t ht,(hs t ht).choose_spec.2] with ω hw hy
  simp only [Y,dite_eq_left ht,Function.comp_apply,evalD,hw,hy]

/-- A time-independent law must coincide with the weak limit. -/
theorem invariant_path_law {X : ℝ → Ω → Fin k → C(ℝ, ℝ)}
    {Z V : Ω → Fin k → C(ℝ, ℝ)}
    (ht : TendstoInDistribution X atTop Z (fun _ => P) P)
    (hi : ∀ t : ℝ, 0 < t → IdentDistrib (X t) V P P) :
    IdentDistrib V Z P P := by
  have hv := (hi 1 one_pos).aemeasurable_snd
  have ht' : TendstoInDistribution X atTop V (fun _ => P) P := by
    refine ⟨ht.forall_aemeasurable,hv,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t h
    exact Subtype.ext (hi t h).map_eq.symm
  exact ⟨hv,ht.aemeasurable_limit,tendstoInDistribution_unique X ht' ht⟩

end StationaryHorizon
