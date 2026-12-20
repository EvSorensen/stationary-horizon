module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem rare {s : ℕ → Set Ω} (hs : ∀ n, NullMeasurableSet (s n) P)
    {ε : ℝ≥0∞} (h : P {ω | ¬ ∀ᶠ n in atTop, ω ∉ s n} < ε) :
    ∀ᶠ n in atTop, P (s n) < ε := by
  let t (k : ℕ) := ⋃ n ≥ k, s n
  have ht (k) : NullMeasurableSet (t k) P :=
    .iUnion fun n => .iUnion fun _ => hs n
  have hm : Antitone t := by
    intro i j hij ω hω
    obtain ⟨n, hn, hs'⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨n, hij.trans hn, hs'⟩
  have he : (⋂ k, t k) = {ω | ¬ ∀ᶠ n in atTop, ω ∉ s n} := by
    ext ω
    simp [t, eventually_atTop]
  have hc := tendsto_measure_iInter_atTop ht hm ⟨0, measure_ne_top _ _⟩
  rw [he] at hc
  filter_upwards [hc.eventually (gt_mem_nhds h)] with n hn
  exact (measure_mono (show s n ⊆ t n from fun ω hω =>
    mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩)).trans_lt hn

/-- One-sided localization. H is a stationary increment. X is a comparison
increment from a start m units away, with both signs reversed for left exits.
The bad events need no measurability assumption. -/
theorem exit_tight_of_comparison {H : ℕ → Ω → ℝ} {A : Ω → ℝ}
    {X : ℕ → ℕ → Ω → ℝ} {L : ℕ → Ω → ℝ} {bad : ℕ → ℕ → Set Ω}
    (hH : ∀ᶠ n in atTop, IdentDistrib (H n) A P P)
    (hm : ∀ m, AEMeasurable (L m) P)
    (hc : ∀ m, TendstoInMeasure P (X m) atTop (L m))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun m => L m ω) atTop atTop)
    (hb : ∀ m, ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∈ bad m n → X m n ω ≤ H n ω)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, P (bad m n) < ε := by
  have hp := ENNReal.half_pos hε.ne'
  have ht : ∀ᶠ k : ℕ in atTop, P (A ⁻¹' Ici (k : ℝ)) < ε / 2 := by
    obtain ⟨_, hA⟩ := hH.exists
    refine rare (fun k => hA.aemeasurable_snd.nullMeasurableSet_preimage measurableSet_Ici) ?_
    refine lt_of_eq_of_lt (ae_iff.mp ?_) hp
    filter_upwards with ω
    exact (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (A ω))).mono fun k hk => hk.not_ge
  obtain ⟨k, hk⟩ := ht.exists
  let e (m : ℕ) := L m ⁻¹' Iic ((k : ℝ) + 1)
  have hq := ENNReal.half_pos hp.ne'
  have hsmall : ∀ᶠ m in atTop, P (e m) < ε / 2 / 2 := by
    refine rare (fun m => (hm m).nullMeasurableSet_preimage measurableSet_Iic)
      (lt_of_eq_of_lt (ae_iff.mp ?_) hq)
    filter_upwards [hl] with ω hω
    exact (hω.eventually (eventually_gt_atTop ((k : ℝ) + 1))).mono fun m hmk => hmk.not_ge
  filter_upwards [hsmall] with m hm'
  have ht' := tendstoInMeasure_iff_dist.mp (hc m) 1 one_pos
  filter_upwards [ht'.eventually (gt_mem_nhds hq), hb m, hH] with n hn hbn hHn
  let d := {ω | 1 ≤ dist (X m n ω) (L m ω)}
  have hsub : bad m n ≤ᵐ[P] (e m ∪ d) ∪ H n ⁻¹' Ici (k : ℝ) := by
    filter_upwards [hbn] with ω hω
    intro h
    rcases le_or_gt (k : ℝ) (H n ω) with h₁ | h₁
    · exact Or.inr h₁
    rcases le_or_gt (L m ω) ((k : ℝ) + 1) with h₂ | h₂
    · exact Or.inl (Or.inl h₂)
    refine Or.inl (Or.inr ?_)
    change 1 ≤ dist (X m n ω) (L m ω)
    rw [dist_comm, Real.dist_eq]
    exact le_trans (by linarith only [h₁, h₂, hω h]) (le_abs_self _)
  have hn' : P (e m ∪ d) < ε / 2 :=
    (measure_union_le _ _).trans_lt ((ENNReal.add_lt_add hm' hn).trans_eq (ENNReal.add_halves _))
  refine (measure_mono_ae hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [hHn.measure_mem_eq measurableSet_Ici]
  exact (ENNReal.add_lt_add hn' hk).trans_eq (ENNReal.add_halves ε)

end StationaryHorizon
