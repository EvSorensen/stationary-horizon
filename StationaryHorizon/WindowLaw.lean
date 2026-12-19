import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {k : ℕ}

def windowClosure (F : Set (Fin k → C(ℝ, ℝ))) (n : ℕ) :=
  closure {g : Fin k → C(ℝ, ℝ) | ∃ f ∈ F, ∀ i, EqOn (g i) (f i) (Icc (-(n+1:ℝ)) (n+1))}

theorem windowClosure_antitone (F : Set (Fin k → C(ℝ, ℝ))) : Antitone (windowClosure F) := by
  intro m n h
  apply closure_mono
  rintro g ⟨f,hf,he⟩
  have hmn : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact ⟨f,hf,fun i => (he i).mono (Icc_subset_Icc (neg_le_neg hmn) hmn)⟩

/-- Agreement on expanding intervals detects every closed set in the compact-open topology. -/
theorem iInter_windowClosure {F : Set (Fin k → C(ℝ, ℝ))} (hf : IsClosed F) :
    (⋂ n, windowClosure F n) = F := by
  let _ := metrizableSpaceMetric (Fin k → C(ℝ, ℝ))
  refine Subset.antisymm ?_ (fun f h => mem_iInter.mpr fun _ =>
    subset_closure ⟨f,h,fun _ => fun _ _ => rfl⟩)
  intro g hg
  have he (n : ℕ) : ∃ p : Fin k → C(ℝ, ℝ), (∃ f ∈ F, ∀ i,
      EqOn (p i) (f i) (Icc (-(n+1:ℝ)) (n+1))) ∧ dist g p < 1/(n+1:ℝ) :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hg n) _ (by positivity)
  choose p hp hd using he
  choose f hF heq using hp
  have ht : Tendsto p atTop (𝓝 g) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).le.trans (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine hf.mem_of_tendsto (f := f) ?_ (.of_forall hF : ∀ᶠ n in atTop, f n ∈ F)
  apply tendsto_pi_nhds.mpr
  intro i
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  refine (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_pi_nhds.mp ht i) K hK).congr ?_
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n hn
  intro x hx
  apply heq n i
  exact abs_le.mp ((show |x| ≤ B by simpa using hB x hx).trans (by linarith))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A stationary comparison process may vary with time. Local agreement with it
in probability suffices for weak convergence of the entire vector of paths. -/
theorem weak_limit_of_local_agreement {X Y : ℝ → Ω → Fin k → C(ℝ, ℝ)}
    {Z : Ω → Fin k → C(ℝ, ℝ)}
    (hx : ∀ t, AEMeasurable (X t) P)
    (hy : ∀ᶠ t in atTop, IdentDistrib (Y t) Z P P)
    (ha : ∀ a : ℝ, 0 < a → Tendsto (fun t =>
      P {ω | ∀ i, ∀ x ∈ Icc (-a) a, X t ω i x = Y t ω i x}) atTop (𝓝 1)) :
    TendstoInDistribution X atTop Z (fun _ => P) P := by
  obtain ⟨_,h₀⟩ := hy.exists
  have hz := h₀.aemeasurable_snd
  refine ⟨hx,hz,tendsto_of_forall_isClosed_limsup_real_le' ?_⟩
  intro F hf
  simp only [ProbabilityMeasure.coe_mk]
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  have ht := tendsto_measure_iInter_atTop (μ := P.map Z)
    (s := windowClosure F) (fun _ => isClosed_closure.measurableSet.nullMeasurableSet)
    (windowClosure_antitone F) ⟨0,measure_ne_top _ _⟩
  rw [iInter_windowClosure hf] at ht
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht) ?_
  refine .of_forall fun n => ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm : MeasurableSet (windowClosure F n) := isClosed_closure.measurableSet
  have hc : IsCoboundedUnder (· ≤ ·) atTop (fun t => (P.map (X t)).real F) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0,eventually_map.mpr (.of_forall fun _ => ENNReal.toReal_nonneg)⟩
  apply limsup_le_of_le hc
  let A := fun t => {ω | ∀ i, ∀ x ∈ Icc (-(n+1:ℝ)) (n+1), X t ω i x = Y t ω i x}
  have hp : Tendsto (fun t => P.real (A t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Measure.real,A,ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ∞)).comp (ha (n+1) (by positivity))
  filter_upwards [hy,hp.eventually (lt_mem_nhds (sub_lt_self _ hε))] with t hd hb
  have hs : A t ⊆ (X t ⁻¹' F)ᶜ ∪ Y t ⁻¹' windowClosure F n := by
    intro ω hw
    by_cases h : X t ω ∈ F
    · exact Or.inr (subset_closure ⟨X t ω,h,fun i x hx => (hw i x hx).symm⟩)
    · exact Or.inl h
  have he := (measureReal_mono (μ := P) hs).trans (measureReal_union_le _ _)
  rw [measureReal_compl₀ ((hx t).nullMeasurableSet_preimage hf.measurableSet),probReal_univ] at he
  have heq : P.real (Y t ⁻¹' windowClosure F n) = (P.map Z).real (windowClosure F n) := by
    rw [Measure.real,hd.measure_mem_eq hm,Measure.real,Measure.map_apply_of_aemeasurable hz hm]
  rw [heq] at he
  change (P.map (X t)).real F ≤ (P.map Z).real (windowClosure F n) + ε
  rw [Measure.real,Measure.map_apply_of_aemeasurable (hx t) hf.measurableSet,← Measure.real]
  linarith

end
end StationaryHorizon
