import StationaryHorizon.CoupledSubsequence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {μ : Measure X} {k : ℕ}

/-- Push coupled inputs through a common, almost everywhere measurable
map at each scale, retaining independence among the noncentral copies. -/
theorem coupled_maps {U : ℕ → Option (Fin k) → Ω → X}
    (hu : ∀ n j, MeasurePreserving (U n j) ν μ)
    (hi : ∀ n, iIndepFun (fun i => U n (some i)) ν)
    {f : ℕ → X → E} (hf : ∀ n, AEMeasurable (f n) μ)
    {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (hp : ∀ n, μ.map (f n) = (p n).toMeasure) (ht : Tendsto p atTop (𝓝 q)) :
    ∃ (P : ℕ → ProbabilityMeasure (Option (Fin k) → E))
      (Q : ProbabilityMeasure (Option (Fin k) → E)) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, ν.map (fun ω j => f (φ n) (U (φ n) j ω)) = (P n).toMeasure) ∧
      Tendsto P atTop (𝓝 Q) ∧ (∀ j, Q.map (fun b => b j) = q) ∧
      iIndepFun (fun i (b : Option (Fin k) → E) => b (some i)) Q.toMeasure := by
  let Y (n : ℕ) (ω : Ω) (j : Option (Fin k)) := f n (U n j ω)
  have hm (n j) : AEMeasurable (fun ω => Y n ω j) ν :=
    (hf n).comp_quasiMeasurePreserving (hu n j).quasiMeasurePreserving
  have hY (n) : AEMeasurable (Y n) ν := AEMeasurable.of_eval (hm n)
  let R (n : ℕ) : ProbabilityMeasure (Option (Fin k) → E) :=
    ⟨ν.map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance⟩
  have hmap (n j) : ν.map (fun ω => Y n ω j) = (p n).toMeasure := by
    have hh : AEMeasurable (f n) (ν.map (U n j)) := by rw [(hu n j).map_eq]; exact hf n
    rw [← hp n, ← (hu n j).map_eq, AEMeasurable.map_map_of_aemeasurable hh
      (hu n j).measurable.aemeasurable]
    rfl
  have hmarg (n j) : (R n).map (fun b => b j) = p n := by
    apply Subtype.ext
    change (ν.map (Y n)).map (fun b => b j) = _
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable (hY n)]
    exact hmap n j
  have hprod (n) : (R n).map (fun b i => b (some i)) = ProbabilityMeasure.pi (fun _ => p n) := by
    have hind : iIndepFun (fun i ω => Y n ω (some i)) ν := by
      apply (hi n).comp₀ (fun _ => f n) (fun i => (hu n (some i)).measurable.aemeasurable)
      intro i
      rw [(hu n (some i)).map_eq]
      exact hf n
    have he := hind.map_fun_eq_pi_map (fun i => hm n (some i))
    simp only [hmap] at he
    apply Subtype.ext
    change (ν.map (Y n)).map (fun b i => b (some i)) = _
    rw [AEMeasurable.map_map_of_aemeasurable
      (Measurable.of_eval fun i => measurable_pi_apply (some i)).aemeasurable (hY n)]
    exact he
  obtain ⟨Q,φ,hφ,hQ,hq,hi'⟩ := coupled_subsequence R ht hmarg hprod
  exact ⟨fun n => R (φ n),Q,φ,hφ,fun _ => rfl,hQ,hq,hi'⟩

end StationaryHorizon
