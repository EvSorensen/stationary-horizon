import StationaryHorizon.WedgeExit

open MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal

namespace StationaryHorizon

variable {a c C ε : ℝ} {t : ℝ≥0}

theorem wedgeMass_antitone (a c : ℝ) : Antitone (wedgeMass a c) := by
  intro t u ht
  have hs : wedge a c u ⊆ relaxed a c t u :=
    fun _ hp => ⟨wedge_antitone a c ht hp,hp.1⟩
  have he := relaxed_integral a c t (u-t)
  rw [add_tsub_cancel_of_le ht] at he
  rw [← he]
  exact setIntegral_mono_set (remaining_integrable _ _).integrableOn
    (ae_restrict_of_forall_mem (measurable_relaxed _ _ _ _)
      (fun p hp => sub_nonneg.mpr (hp.2 u le_rfl).le))
    (Filter.Eventually.of_forall fun _ hp => hs hp)

theorem lostBand_probability (ht : 0 < t) (he : 0 < ε) (hc : 0 ≤ c) :
    doubleWiener.real (middleBand a c ε C t) * doubleWiener.real (exitBlock ε c C) ≤
      doubleWiener.real (lostBand a c ε t) := by
  have hscale := (unitScale_preserves ht).prod (unitScale_preserves ht)
  rw [← hscale.measureReal_preimage (measurable_exitBlock ε c C).nullMeasurableSet,
    ← measureReal_prod_prod,← (pairRestart_law t).measureReal_preimage
      (measurable_lostBand a c ε t).nullMeasurableSet,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hx : ∀ᵐ q ∂doubleWiener, q.1 0 = 0 ∧ q.2 0 = 0 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae
      DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero).and
      (measurePreserving_snd.quasiMeasurePreserving.ae
        DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hx] with p hp
  intro hw
  exact exitBlock_forces_loss ht he hc hw.1 hw.2 hp.1 hp.2

theorem wedgeMass_loss (a c ε : ℝ) (t : ℝ≥0) :
    doubleWiener.real (lostBand a c ε t) * (ε/2 * √(t:ℝ)) ≤
      wedgeMass a c t - wedgeMass a c (t+t) := by
  have hs : wedge a c (t+t) ⊆ relaxed a c t (t+t) :=
    fun _ hp => ⟨wedge_antitone a c le_self_add hp,hp.1⟩
  have hi := remaining_integrable a (t+t)
  have hw := setIntegral_sdiff (wedge_measurable _ _ _) hi.integrableOn hs
  rw [relaxed_integral] at hw
  refine le_trans ?_ hw.le
  have hl : lostBand a c ε t ⊆ relaxed a c t (t+t) \ wedge a c (t+t) := inter_subset_left
  have nn : 0 ≤ᵐ[doubleWiener.restrict (relaxed a c t (t+t) \ wedge a c (t+t))]
      remaining a (t+t) :=
    ae_restrict_of_forall_mem ((measurable_relaxed _ _ _ _).diff (wedge_measurable _ _ _))
      (fun p hp => sub_nonneg.mpr (hp.1.2 _ le_rfl).le)
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn nn
    (Filter.Eventually.of_forall fun _ hp => hl hp))
  exact setIntegral_ge_of_const_le (measurable_lostBand _ _ _ _) (measure_ne_top _ _)
    (fun _ hp => hp.2) hi.integrableOn

end StationaryHorizon
