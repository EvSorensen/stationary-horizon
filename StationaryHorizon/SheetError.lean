module

public import StationaryHorizon.Localization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exponential moment in DOV controls convergence in probability.
Subtracting one before applying Markov's inequality is essential. -/
theorem convergence_of_error_weight {E : Type*} [PseudoMetricSpace E]
    {F : ℕ → Ω → E} {G : Ω → E} {a : ℝ} (ha : 1 < a)
    (hi : ∀ᶠ n in atTop, Integrable
      (fun ω => a ^ (dist (F n ω) (G ω) ^ ((3 : ℝ) / 2))) P)
    (ht : Tendsto (fun n => ∫ ω, a ^ (dist (F n ω) (G ω) ^ ((3 : ℝ) / 2)) ∂P)
      atTop (𝓝 1)) : TendstoInMeasure P F atTop G := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  let c := a ^ (ε ^ ((3 : ℝ) / 2)) - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow ha (Real.rpow_pos_of_pos hε _))
  have ht' := (ht.sub_const 1).div_const c
  rw [sub_self, zero_div] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hi] with n hn
  let w (ω : Ω) := a ^ (dist (F n ω) (G ω) ^ ((3 : ℝ) / 2))
  have hw : 0 ≤ᵐ[P] fun ω => w ω - 1 :=
    Eventually.of_forall fun ω => sub_nonneg.mpr (Real.one_le_rpow ha.le
      (Real.rpow_nonneg dist_nonneg _))
  have hsub : {ω | ε ≤ dist (F n ω) (G ω)} ⊆ {ω | c ≤ w ω - 1} :=
    fun _ h => sub_le_sub (Real.rpow_le_rpow_of_exponent_le ha.le
      (Real.rpow_le_rpow hε.le h (by norm_num))) le_rfl
  have hb := mul_meas_ge_le_integral_of_nonneg hw (hn.sub (integrable_const 1)) c
  rw [integral_sub hn (integrable_const 1), integral_const, probReal_univ, one_smul] at hb
  exact (measureReal_mono hsub).trans ((le_div_iff₀' hc).mpr hb)

variable {S : ℕ → Ω → C(ℝ × ℝ, ℝ)} {L : Ω → C(ℝ × ℝ, ℝ)} {K : Set (ℝ × ℝ)}
  [CompactSpace K]

/-- Apply the moment bound to the supremum norm on a compact window. -/
theorem sheet_convergence {a : ℝ} (ha : 1 < a)
    (hi : ∀ᶠ n in atTop, Integrable
      (fun ω => a ^ (‖(S n ω - L ω).restrict K‖ ^ ((3 : ℝ) / 2))) P)
    (ht : Tendsto (fun n => ∫ ω, a ^ (‖(S n ω - L ω).restrict K‖ ^ ((3 : ℝ) / 2)) ∂P)
      atTop (𝓝 1)) :
    TendstoInMeasure P (fun n ω => (S n ω).restrict K) atTop (fun ω => (L ω).restrict K) := by
  apply convergence_of_error_weight ha <;> simp only [dist_eq_norm]
  · exact hi
  · exact ht

omit [IsProbabilityMeasure P] in
/-- A pair of evaluations on the same compact set gives the comparison
increment needed for localization, in either orientation. -/
theorem sheet_increment_convergence
    (h : TendstoInMeasure P (fun n ω => (S n ω).restrict K) atTop
      (fun ω => (L ω).restrict K)) {p q : ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K) :
    TendstoInMeasure P (fun n ω => S n ω q - S n ω p) atTop
      (fun ω => L ω q - L ω p) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hc := tendstoInMeasure_iff_dist.mp h _ (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => zero_le) fun n => measure_mono ?_
  intro ω hω
  have hbound (x : K) : dist (S n ω x) (L ω x) ≤
      dist ((S n ω).restrict K) ((L ω).restrict K) :=
    ContinuousMap.dist_apply_le_dist (f := (S n ω).restrict K) (g := (L ω).restrict K) x
  have he : ε ≤ dist (S n ω q - S n ω p) (L ω q - L ω p) := hω
  have hd := he.trans (dist_sub_sub_le _ _ _ _)
  change ε / 2 ≤ dist ((S n ω).restrict K) ((L ω).restrict K)
  linarith only [hd, hbound ⟨p, hp⟩, hbound ⟨q, hq⟩]

end StationaryHorizon
