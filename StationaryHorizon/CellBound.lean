import StationaryHorizon.WedgeRate

open MeasureTheory Set Filter Real
open scoped NNReal Topology

namespace StationaryHorizon

noncomputable section

def cellBound (n : ℕ) (a : ℝ) :=
  doubleWiener.real (wedge a 2 n) * wiener.real (survives n a)

theorem cellBound_nonneg (n : ℕ) (a : ℝ) : 0 ≤ cellBound n a :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

theorem cellBound_mono (n : ℕ) : Monotone (cellBound n) := by
  intro a b hab
  have hs : survives n a ⊆ survives n b := fun _ h t ht => (h t ht).trans_le hab
  have hw : wedge a 2 n ⊆ wedge b 2 n := fun _ h => ⟨hs h.1,fun t ht =>
    (h.2 t ht).trans (by gcongr)⟩
  exact mul_le_mul (measureReal_mono hw) (measureReal_mono hs) measureReal_nonneg measureReal_nonneg

theorem cellBound_upper (n : ℕ) {a : ℝ} (ha : 0 < a) :
    n * cellBound n a ≤ (√(n:ℝ) * doubleWiener.real (wedge a 2 n)) * (2*a) ∧
    n * cellBound n a ≤ 4 * a^2 := by
  by_cases hn : n = 0
  · subst n
    simp [sq_nonneg]
  have ht : 0 < ((n:ℝ≥0):ℝ) := by positivity
  have hs : √(n:ℝ) * wiener.real (survives n a) ≤ 2*a := by
    have h := (le_div_iff₀ (sqrt_pos.mpr ht)).mp (survival_bound ht ha)
    simpa only [NNReal.coe_natCast,mul_comm] using h
  have hp : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
  have hw : √(n:ℝ) * doubleWiener.real (wedge a 2 n) ≤ 2*a := by
    rw [← hp.measureReal_preimage (survives_open n a).measurableSet.nullMeasurableSet] at hs
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ h => h.1)) (sqrt_nonneg _)).trans hs
  have he : n * cellBound n a = (√(n:ℝ) * doubleWiener.real (wedge a 2 n)) *
      (√(n:ℝ) * wiener.real (survives n a)) := by
    rw [mul_mul_mul_comm, mul_self_sqrt (Nat.cast_nonneg n)]
    rfl
  rw [he]
  have hl := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (sqrt_nonneg (n:ℝ)) (measureReal_nonneg (μ := doubleWiener) (s := wedge a 2 n)))
  exact ⟨hl,hl.trans ((mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2*a)).trans_eq (by ring))⟩

theorem cellBound_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => n * cellBound n a) atTop (𝓝 0) := by
  have hw := ((wedge_rate ha (by norm_num : (0:ℝ) ≤ 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))).mul_const (2*a)
  simp only [Function.comp_def,NNReal.coe_natCast,zero_mul] at hw
  exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (cellBound_nonneg n a))
    (fun n => (cellBound_upper n ha).1) hw

end
end StationaryHorizon
