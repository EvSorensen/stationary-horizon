import StationaryHorizon.IncrementPathLaw
import StationaryHorizon.RestartAtOnset

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set
open scoped NNReal

namespace StationaryHorizon

theorem maximumPast_pos {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ w ∂wiener, 0 < maximumPast ξ w := by
  have h := wiener_negative_drift hξ (le_refl 0)
  simp only [mul_zero,neg_zero,Real.exp_zero,sub_self] at h
  have hs := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have ha : ∀ᵐ w ∂wiener, ¬ (∀ t : ℝ≥0, w t + -ξ/2*(t:ℝ) ≤ 0) := by
    rw [ae_iff]
    simpa only [not_not] using hs
  filter_upwards [drift_bdd_ae hξ,ha] with w hw hn
  exact lt_of_not_ge fun he => hn ((maximumPast_le hw le_rfl).mp he)

theorem independentGap_restart {ξ : ℝ} (hξ : 0 < ξ) :
    RestartAtOnset doubleWiener (independentGap ξ) (2*ξ) := by
  let W := fun p : WienerPair => -maximumPast ξ p.1
  let X := fun p : WienerPair => driftDriver (2*ξ) (unitScale 4 p.2)
  have h₄ := unitScale_preserves (by norm_num : (0:ℝ≥0) < 4)
  have hd : MeasurePreserving (driftDriver (2*ξ)) wiener (driverLaw (2*ξ)) :=
    ⟨measurable_driftDriver _,rfl⟩
  have hx : HasLaw X (driverLaw (2*ξ)) doubleWiener :=
    (hd.comp (h₄.comp measurePreserving_snd)).hasLaw
  have hw : ∀ᵐ p ∂doubleWiener, W p < 0 := by
    have hf : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
    exact (hf.quasiMeasurePreserving.ae (maximumPast_pos hξ)).mono fun p h => neg_neg_of_pos h
  have hm := (measurable_maximumPast ξ).neg
  have hi : IndepFun W X doubleWiener := indepFun_prod hm (hd.measurable.comp h₄.measurable)
  have hr := delayed_restart hx hw hi (hm.comp measurable_fst) (by positivity)
  simp only [W,neg_neg] at hr
  exact hr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.increment_restart (h : HorizonLaws P G) (a : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    RestartAtOnset P (fun ω => rightIncrement (G ω a) (G ω (a+ξ))) (2*ξ) :=
  (independentGap_restart hξ).transfer (measurable_independentGap ξ) (h.rightIncrement_law a hξ)

/-- Corollary 8.5, for every integer index, including the cell ending at zero. -/
theorem HorizonLaws.dyadic_restart (h : HorizonLaws P G) (n : ℕ) (i : ℤ) :
    RestartAtOnset P (fun ω => rightIncrement
      (G ω (((i-1:ℤ):ℝ)*2^(-(n:ℤ)))) (G ω ((i:ℝ)*2^(-(n:ℤ))))) (2^(-(n:ℤ)+1)) := by
  have hr := h.increment_restart (((i-1:ℤ):ℝ)*2^(-(n:ℤ))) (ξ := 2^(-(n:ℤ))) (by positivity)
  rw [show (((i-1:ℤ):ℝ)*2^(-(n:ℤ))) + 2^(-(n:ℤ)) = (i:ℝ)*2^(-(n:ℤ)) by
    push_cast; ring] at hr
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)]
  exact hr

end StationaryHorizon
