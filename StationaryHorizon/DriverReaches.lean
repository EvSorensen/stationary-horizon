import StationaryHorizon.KilledMean
import StationaryHorizon.PassageMark

open MeasureTheory ProbabilityTheory PathLaws Real Set
open scoped NNReal

namespace StationaryHorizon

theorem reaches_level {α a : ℝ} (hα : 0 ≤ α) (ha : 0 < a) :
    ∀ᵐ w ∂driverLaw α, Reaches w a := by
  have hm : MeasurableSet {w : WienerPath | Reaches w a} :=
    measurable_reaches.preimage (measurable_id.prodMk measurable_const)
  apply (ae_map_iff (measurable_driftDriver α).aemeasurable hm).mpr
  rw [ae_iff]
  let S := {w | ¬ Reaches (driftDriver α w) a}
  change wiener S = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hn
  have hp : 0 < wiener.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let x := 2*a/wiener.real S + 1
  have hx : 0 < x := by unfold x; positivity
  let T : ℝ≥0 := ⟨x^2,sq_nonneg _⟩
  have ht : 0 < (T:ℝ) := pow_pos hx _
  have hs : S ⊆ survives T a := by
    intro w hw u _
    exact lt_of_not_ge fun hu => hw ⟨u,show a ≤ 2*w u + α*(u:ℝ) from by
      linarith only [hu,ha,mul_nonneg hα (show 0 ≤ (u:ℝ) by positivity)]⟩
  have h := (measureReal_mono hs).trans (survival_bound ht ha)
  change wiener.real S ≤ 2*a/√(x^2) at h
  rw [sqrt_sq hx.le,le_div_iff₀ hx] at h
  unfold x at h
  rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at h
  exact hp.not_ge (by linarith only [h])

theorem driver_reaches {α : ℝ} (hα : 0 ≤ α) :
    ∀ᵐ w ∂driverLaw α, ∀ a : ℝ, Reaches w a := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    reaches_level hα (show 0 < (n:ℝ)+1 by positivity)] with w hw
  intro a
  obtain ⟨n,hn⟩ := exists_nat_ge a
  obtain ⟨t,ht⟩ := hw n
  exact ⟨t,(hn.trans (lt_add_one _).le).trans ht⟩

end StationaryHorizon
