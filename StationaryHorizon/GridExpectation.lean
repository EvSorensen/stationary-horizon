import StationaryHorizon.GridCounts
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ → ℝ} {q : ℝ → ℝ} {r : ℝ}

def totalChanges (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ n, (gridChanges f n a b : ℝ≥0∞)

omit [MeasurableSpace Ω] in
theorem gridChanges_zero (X : Ω → ℝ → ℝ) (a b : ℝ) :
    (fun ω => (gridChanges (X ω) 0 a b : ℝ≥0∞)) =
      {ω | X ω a ≠ X ω b}.indicator 1 := by
  funext ω
  by_cases h : X ω a = X ω b <;> simp [gridChanges, indicator, h]

theorem measurable_gridChanges (hm : ∀ x, Measurable fun ω => X ω x)
    (n : ℕ) (a b : ℝ) : Measurable fun ω => (gridChanges (X ω) n a b : ℝ≥0∞) := by
  induction n generalizing a b with
  | zero =>
    rw [gridChanges_zero]
    exact measurable_one.indicator (measurableSet_eq_fun (hm a) (hm b)).compl
  | succ n ih =>
    simp only [gridChanges, Nat.cast_add]
    exact (ih a _).add (ih _ b)

theorem expected_gridChanges (hm : ∀ x, Measurable fun ω => X ω x)
    (hq : ∀ x y, x < y → P {ω | X ω x ≠ X ω y} = ENNReal.ofReal (q (y-x)))
    (n : ℕ) {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, (gridChanges (X ω) n a b : ℝ≥0∞) ∂P) =
      (2:ℝ≥0∞)^n * ENNReal.ofReal (q ((b-a)/2^n)) := by
  induction n generalizing a b with
  | zero =>
    have hs : MeasurableSet {ω | X ω a ≠ X ω b} := (measurableSet_eq_fun (hm a) (hm b)).compl
    rw [gridChanges_zero, pow_zero, pow_zero, one_mul, div_one, ← hq a b hab]
    exact lintegral_indicator_one hs
  | succ n ih =>
    have ha : a < (a+b)/2 := by linarith
    have hb : (a+b)/2 < b := by linarith
    simp only [gridChanges, Nat.cast_add]
    rw [lintegral_add_left (measurable_gridChanges hm n a _) _, ih ha, ih hb,
      show ((a+b)/2-a)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,
      show (b-(a+b)/2)/2^n = (b-a)/2^(n+1) by rw [pow_succ]; ring,
      ← add_mul, ← two_mul, pow_succ' (2:ℝ≥0∞)]

/-- An interval of length h changes value with probability q(h).
A finite right derivative at zero controls all sample-path changes,
without an independence assumption on adjacent cells. -/
theorem expected_totalChanges (hm : ∀ x, Measurable fun ω => X ω x)
    (ho : ∀ᵐ ω ∂P, Monotone (X ω))
    (hq : ∀ x y, x < y → P {ω | X ω x ≠ X ω y} = ENNReal.ofReal (q (y-x)))
    (hr : Tendsto (fun h => q h / h) (𝓝[>] 0) (𝓝 r)) {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, totalChanges (X ω) a b ∂P) = ENNReal.ofReal ((b-a)*r) := by
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => (gridChanges (X ω) n a b : ℝ≥0∞)) := by
    filter_upwards [ho] with ω hω
    exact fun _ _ h => Nat.cast_le.mpr (gridChanges_mono hω hab.le h)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (F := fun ω => totalChanges (X ω) a b)
    (fun n => (measurable_gridChanges hm n a b).aemeasurable) hmono
    (hmono.mono fun _ h => tendsto_atTop_iSup h)
  have hpos := sub_pos.mpr hab
  have hdiv : Tendsto (fun n : ℕ => (b-a)/2^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
      .of_forall fun n => show 0 < (b-a)/2^n by positivity⟩
  refine tendsto_nhds_unique hlim ?_
  refine ((ENNReal.continuous_ofReal.tendsto _).comp
    ((hr.comp hdiv).const_mul (b-a))).congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply, expected_gridChanges hm hq n hab]
  rw [show (b-a) * (q ((b-a)/2^n) / ((b-a)/2^n)) = 2^n * q ((b-a)/2^n) by field_simp,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem finite_range_of_change_rate (hm : ∀ x, Measurable fun ω => X ω x)
    (ho : ∀ᵐ ω ∂P, Monotone (X ω))
    (hc : ∀ ω x, ContinuousWithinAt (X ω) (Ici x) x)
    (hq : ∀ x y, x < y → P {ω | X ω x ≠ X ω y} = ENNReal.ofReal (q (y-x)))
    (hr : Tendsto (fun h => q h / h) (𝓝[>] 0) (𝓝 r)) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, (X ω '' Icc a b).Finite := by
  have he := expected_totalChanges hm ho hq hr hab
  have hf : Measurable (fun ω => totalChanges (X ω) a b) :=
    Measurable.iSup fun n => measurable_gridChanges hm n a b
  filter_upwards [ho, ae_lt_top hf (he.trans_ne ENNReal.ofReal_ne_top)] with ω hω hfin
  have hb : BddAbove (range fun n => gridChanges (X ω) n a b) := by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ne_of_lt hfin)
    refine ⟨k, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact Nat.cast_le (α := ℝ≥0∞) |>.mp ((le_iSup
      (fun j => (gridChanges (X ω) j a b : ℝ≥0∞)) n).trans hk.le)
  obtain ⟨N,hN⟩ := grid_stabilizes hω (hc ω) hab.le hb
  rw [← hN N le_rfl]
  exact Finset.finite_toSet _

end
end StationaryHorizon
