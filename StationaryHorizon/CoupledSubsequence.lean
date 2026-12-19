import PathLaws.LastPassage.BrownianLimitSlabIndependence

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StationaryHorizon

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}

/-- Take a common weak limit of a central field and finitely many
independent copies. Their dependence on the center is unrestricted. -/
theorem coupled_subsequence
    (P : ℕ → ProbabilityMeasure (Option (Fin k) → E)) (ht : Tendsto p atTop (𝓝 q))
    (hm : ∀ n j, (P n).map (fun b => b j) = p n)
    (hp : ∀ n, (P n).map (fun b i => b (some i)) = ProbabilityMeasure.pi (fun _ => p n)) :
    ∃ (Q : ProbabilityMeasure (Option (Fin k) → E)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => P (φ n)) atTop (𝓝 Q) ∧
      (∀ j, Q.map (fun b => b j) = q) ∧
      iIndepFun (fun i (b : Option (Fin k) → E) => b (some i)) Q.toMeasure := by
  have htight : IsTightMeasureSet (range (fun n => (p n).toMeasure)) := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable E
    have hc : IsCompact (closure (range p)) :=
      ht.isCompact_insert_range.closure_of_subset (subset_insert _ _)
    apply (isTightMeasureSet_of_isCompact_closure hc).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨p n,mem_range_self n,rfl⟩
  obtain ⟨Q,φ,hφ,hQ⟩ := exists_subseq_tendsto_of_countable_marginals
    (fun _ : Option (Fin k) => E) P (fun i => by simp only [hm]; exact htight)
  have hq (j : Option (Fin k)) : Q.map (fun b => b j) = q := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ (continuous_apply j)
    exact tendsto_nhds_unique h ((ht.comp hφ.tendsto_atTop).congr'
      (.of_forall fun n => (hm (φ n) j).symm))
  refine ⟨Q,φ,hφ,hQ,hq,?_⟩
  have hc : Continuous (fun b : Option (Fin k) → E => fun i => b (some i)) :=
    continuous_pi fun _ => continuous_apply _
  have he := finite_product_law_of_tendsto (α := fun _ : Fin k => E)
    (fun n => (P (φ n)).map (fun b i => b (some i))) (fun _ n => p (φ n))
    (Q.map (fun b i => b (some i))) (fun _ => q)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hc)
    (fun _ => ht.comp hφ.tendsto_atTop) (.of_forall fun n => hp (φ n))
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (some i)).aemeasurable)).mpr
  have hm' (i : Fin k) : Q.toMeasure.map (fun b => b (some i)) = q.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hq (some i))
  simp only [hm']
  exact congrArg ProbabilityMeasure.toMeasure he

end StationaryHorizon
