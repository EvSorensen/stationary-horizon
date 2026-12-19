import StationaryHorizon.KilledMean

open MeasureTheory ProbabilityTheory PathLaws Set Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

abbrev WienerPair := WienerPath × WienerPath

abbrev doubleWiener := wiener.prod wiener

/-- A wedge in orthogonal Brownian coordinates. The first coordinate
measures distance to the vertex along the axis. -/
def wedge (a c : ℝ) (t : ℝ≥0) : Set WienerPair :=
  {p | p.1 ∈ survives t a ∧ ∀ s ≤ t, |p.2 s| ≤ c * (a - p.1 s)}

def remaining (a : ℝ) (t : ℝ≥0) (p : WienerPair) := a - p.1 t

def wedgeMass (a c : ℝ) (t : ℝ≥0) :=
  ∫ p in wedge a c t, remaining a t p ∂doubleWiener

theorem wedge_measurable (a c : ℝ) (t : ℝ≥0) : MeasurableSet (wedge a c t) := by
  unfold wedge
  simp only [ofPred_and,ofPred_forall]
  refine (measurable_fst (survives_open t a).measurableSet).inter ?_
  exact (isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const s).comp continuous_snd).abs
      (continuous_const.mul (continuous_const.sub
        ((continuous_eval_const s).comp continuous_fst)))).measurableSet

theorem remaining_integrable (a : ℝ) (t : ℝ≥0) :
    Integrable (remaining a t) doubleWiener :=
  (show MeasurePreserving Prod.fst doubleWiener wiener from measurePreserving_fst).hasLaw.integrable_comp
    ((integrable_const a).sub (integrable_wiener_end t))

variable {a c : ℝ} {s t : ℝ≥0} {p : WienerPair}

theorem wedge_pos (hp : p ∈ wedge a c t) : 0 < remaining a t p :=
  sub_pos.mpr (hp.1 t le_rfl)

theorem wedge_antitone (a c : ℝ) : Antitone (wedge a c) := by
  intro s t hst p hp
  exact ⟨fun u hu => hp.1 _ (hu.trans hst),fun u hu => hp.2 _ (hu.trans hst)⟩

theorem wedgeMass_nonneg (a c : ℝ) (t : ℝ≥0) : 0 ≤ wedgeMass a c t :=
  setIntegral_nonneg (wedge_measurable _ _ _) fun _ hp => (wedge_pos hp).le

theorem wedgeMass_le (ha : 0 < a) (c : ℝ) (t : ℝ≥0) : wedgeMass a c t ≤ a := by
  have hh : (∫ p in Prod.fst ⁻¹' survives t a, remaining a t p ∂doubleWiener) = a := by
    rw [← integral_indicator (measurable_fst (survives_open t a).measurableSet)]
    have hp : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
    have hw : Measurable (fun w : WienerPath => a - w t) :=
      measurable_const.sub (ContinuousMap.measurable_eval t)
    have he := hp.hasLaw.integral_comp (hw.indicator (survives_open t a).measurableSet).aestronglyMeasurable
    rw [integral_indicator (survives_open t a).measurableSet,killed_mean t ha] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p.1 ∈ survives t a
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' survives t a from h),Function.comp_apply,
        indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' survives t a from h),Function.comp_apply,
        indicator_of_notMem h]
  refine le_trans ?_ hh.le
  apply setIntegral_mono_set (remaining_integrable a t).integrableOn
    (ae_restrict_of_forall_mem (measurable_fst (survives_open t a).measurableSet)
      (fun p hp => sub_nonneg.mpr (le_of_lt (hp t le_rfl))))
  exact Filter.Eventually.of_forall fun _ hp => hp.1

end
end StationaryHorizon
