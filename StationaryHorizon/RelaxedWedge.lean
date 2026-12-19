import StationaryHorizon.PairRestart

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal

namespace StationaryHorizon

noncomputable section

/-- Impose the wedge up to t but retain only the half-plane after t. -/
def relaxed (a c : ℝ) (t u : ℝ≥0) : Set WienerPair :=
  wedge a c t ∩ Prod.fst ⁻¹' survives u a

theorem measurable_relaxed (a c : ℝ) (t u : ℝ≥0) : MeasurableSet (relaxed a c t u) :=
  (wedge_measurable _ _ _).inter (measurable_fst (survives_open _ _).measurableSet)

theorem relaxed_conditional (a c : ℝ) (t s : ℝ≥0) (p : WienerPair) :
    (∫ q, (relaxed a c t (t+s)).indicator (remaining a (t+s))
      (pairRestart t p q) ∂doubleWiener) =
      (wedge a c t).indicator (remaining a t) p := by
  by_cases hp : p ∈ wedge a c t
  · let b := remaining a t p
    have hb : 0 < b := wedge_pos hp
    rw [indicator_of_mem hp]
    have m : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
    have hw : Measurable (fun w : WienerPath => b - w s) :=
      measurable_const.sub (ContinuousMap.measurable_eval s)
    have he := m.hasLaw.integral_comp (hw.indicator (survives_open s b).measurableSet).aestronglyMeasurable
    rw [integral_indicator (survives_open s b).measurableSet,killed_mean s hb] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [m.quasiMeasurePreserving.ae
      DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with q hq
    have hm : pairRestart t p q ∈ relaxed a c t (t+s) ↔ q.1 ∈ survives s b :=
      ⟨fun h => (restart_survives hp.1 hq).mp h.2,fun h =>
        ⟨(wedge_restart le_rfl a c p q).mpr hp,(restart_survives hp.1 hq).mpr h⟩⟩
    by_cases hs : q.1 ∈ survives s b
    · rw [indicator_of_mem (hm.mpr hs),Function.comp_apply,indicator_of_mem hs]
      change a - restartAt t (p.1,q.1) (t+s) = a - p.1 t - q.1 s
      rw [restart_above _ _ _ hq,sub_add_eq_sub_sub]
    · rw [indicator_of_notMem (mt hm.mp hs),Function.comp_apply,indicator_of_notMem hs]
  · rw [indicator_of_notMem hp]
    apply integral_eq_zero_of_ae
    filter_upwards with q
    exact indicator_of_notMem (fun h => hp ((wedge_restart le_rfl a c p q).mp h.1)) _

/-- After dropping one constraint, the expected remaining distance is
conserved exactly. -/
theorem relaxed_integral (a c : ℝ) (t s : ℝ≥0) :
    (∫ p in relaxed a c t (t+s), remaining a (t+s) p ∂doubleWiener) = wedgeMass a c t := by
  let F := (relaxed a c t (t+s)).indicator (remaining a (t+s))
  have hi : Integrable F doubleWiener :=
    (remaining_integrable _ _).indicator (measurable_relaxed _ _ _ _)
  have hm := (pairRestart_law t).hasLaw
  rw [← integral_indicator (measurable_relaxed _ _ _ _),
    ← hm.integral_comp hi.aestronglyMeasurable,integral_prod _ (hm.integrable_comp hi)]
  unfold wedgeMass
  rw [← integral_indicator (wedge_measurable _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (relaxed_conditional a c t s))

end
end StationaryHorizon
