module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace StationaryHorizon

/-- A height dominates all competitors on the large interval up to δ
and is achieved up to δ on the smaller one. -/
def WindowBound (F : ℝ → ℝ) (H m r δ : ℝ) : Prop :=
  (∀ y, |y| ≤ r → F y ≤ H + δ) ∧ ∃ z, |z| ≤ m ∧ H ≤ F z + δ

def MaxWithin (F : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ z, |z| ≤ m ∧ ∀ y, F y ≤ F z

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ → ℝ} {H : ℕ → Ω → ℝ}

/-- Local approximation with tight maximizers forces attainment of the
limiting supremum. Increasing unions work for outer measures, so no choice
of a measurable maximizer is needed. -/
theorem maxWithin_tight (hc : ∀ ω, Continuous (F ω)) {m : ℕ} {ε : ℝ≥0∞}
    (h : ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      P {ω | ¬ WindowBound (F ω) (H k ω) m (m + (r : ℝ)) δ} < ε) :
    P {ω | ¬ MaxWithin (F ω) m} ≤ ε := by
  let d (r : ℕ) : ℝ := 1 / (r + 1 : ℝ)
  let B (r : ℕ) := {ω | ∃ y, |y| ≤ (m : ℝ) + r ∧
    ∀ z, |z| ≤ (m : ℝ) → F ω z + 2 * d r < F ω y}
  have hB : Monotone B := by
    intro r s hrs ω hω
    obtain ⟨y, hy, he⟩ := hω
    have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
    have hd : d s ≤ d r := one_div_le_one_div_of_le (by positivity) (by gcongr)
    refine ⟨y, hy.trans (by gcongr), fun z hz => ?_⟩
    linarith only [hd, he z hz]
  have hsub : {ω | ¬ MaxWithin (F ω) m} ⊆ ⋃ r, B r := by
    intro ω hw
    obtain ⟨z, hz, hz'⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show -(m : ℝ) ≤ m by simp)) (hc ω).continuousOn
    have he : ¬ ∀ y, F ω y ≤ F ω z := fun he => hw ⟨z, abs_le.mpr hz, he⟩
    obtain ⟨y, hy⟩ := not_forall.mp he
    have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨r, hr, hd⟩ := ((tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop |y|)).and (ht.eventually
        (gt_mem_nhds (show 0 < (F ω y - F ω z) / 2 by linarith only [hy])))).exists
    refine mem_iUnion.mpr ⟨r, y, hr.le.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
    intro u hu
    have hu' : F ω u ≤ F ω z := hz' (abs_le.mp hu)
    linarith only [hd, hu']
  refine (measure_mono hsub).trans ?_
  rw [hB.measure_iUnion]
  refine iSup_le fun r => ?_
  obtain ⟨k, hk⟩ := (h r (d r) (by unfold d; positivity)).exists
  refine (measure_mono ?_).trans hk.le
  rintro ω ⟨y, hy, he⟩ ⟨hl, z, hz, hu⟩
  linarith only [he z hz, hl y hy, hu]

/-- Tightness and compact approximation suffice for both existence and
convergence of the unrestricted variational value. -/
theorem variational_limit (hc : ∀ ω, Continuous (F ω))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, P {ω | ¬ WindowBound (F ω) (H k ω) m (m + (r : ℝ)) δ} < ε) :
    (∀ᵐ ω ∂P, ∃ z, ∀ y, F ω y ≤ F ω z) ∧
    TendstoInMeasure P H atTop (fun ω => sSup (range (F ω))) := by
  constructor
  · rw [ae_iff]
    by_contra hn
    obtain ⟨ε, hε, he⟩ := exists_between (pos_of_ne_zero hn)
    obtain ⟨m, hm⟩ := (h ε hε).exists
    refine he.not_ge ((measure_mono ?_).trans (maxWithin_tight hc hm))
    rintro ω hw ⟨z, _, hz⟩
    exact hw ⟨z, hz⟩
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  refine tendsto_order.mpr ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, fun ε hε => ?_⟩
  obtain ⟨η, hη, he⟩ := exists_between (ENNReal.half_pos hε.ne')
  obtain ⟨m, hm⟩ := (h η hη).exists
  have hb := (maxWithin_tight hc hm).trans_lt he
  filter_upwards [hm 0 (δ/2) (by positivity)] with k hk
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hb (hk.trans he)).trans_eq (ENNReal.add_halves ε)))
  intro ω hw
  by_contra! hn
  have hb' : MaxWithin (F ω) m := by_contra fun h' => hn (Or.inl h')
  have hk' : WindowBound (F ω) (H k ω) m (m + ((0 : ℕ) : ℝ)) (δ/2) :=
    by_contra fun h' => hn (Or.inr h')
  obtain ⟨z, hz, hz'⟩ := hb'
  obtain ⟨hl, u, _, hu⟩ := hk'
  have hg : IsGreatest (range (F ω)) (F ω z) :=
    ⟨mem_range_self z, by rintro _ ⟨y, rfl⟩; exact hz' y⟩
  change δ ≤ dist (H k ω) (sSup (range (F ω))) at hw
  rw [hg.csSup_eq, Real.dist_eq] at hw
  exact hw.not_gt (abs_lt.mpr (by
    constructor <;> linarith only [hl z (by simpa using hz), hu, hz' u, hδ]))

end StationaryHorizon
