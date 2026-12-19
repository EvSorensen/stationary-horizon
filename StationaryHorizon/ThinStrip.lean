import StationaryHorizon.PairRestart

open MeasureTheory ProbabilityTheory PathLaws Real Set
open scoped NNReal

namespace StationaryHorizon

theorem product_mass_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {A : Set X} (ha : MeasurableSet A)
    {B : ℝ} (hb : ∀ x, ν.real {y | (x,y) ∈ S} ≤ A.indicator (fun _ => B) x) :
    (μ.prod ν).real S ≤ μ.real A * B := by
  have hi : Integrable (S.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one hs,integral_prod _ hi,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator ha]
  apply integral_mono hi.integral_prod_left ((integrable_const _).indicator ha)
  intro x
  have hm : MeasurableSet {y | (x,y) ∈ S} := hs.preimage (measurable_const.prodMk measurable_id)
  refine le_trans ?_ (hb x)
  rw [← integral_indicator_one hm]
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => by
    by_cases h : (x,y) ∈ S <;> simp [indicator,h]))

variable {a r : ℝ} {t : ℝ≥0}

theorem thin_strip (ht : 0 < (t:ℝ)) (ha : 0 < a) (hr : 0 ≤ r) :
    wiener.real {w : WienerPath | w ∈ survives (t+t) a ∧ a - w (t+t) ≤ r} ≤
      (2*a / √(t:ℝ)) * (2*r / √(t:ℝ)) := by
  let S := {p : WienerPath × WienerPath | p.1 ∈ survives t a ∧
    p.2 t ∈ Icc (a - p.1 t - r) (a - p.1 t + r)}
  have hm : MeasurableSet S := by
    have h₁ : Measurable (fun p : WienerPair => p.1 t) := (ContinuousMap.measurable_eval t).comp measurable_fst
    have h₂ : Measurable (fun p : WienerPair => p.2 t) := (ContinuousMap.measurable_eval t).comp measurable_snd
    exact (measurable_fst (survives_open _ _).measurableSet).inter
      ((measurableSet_le ((measurable_const.sub h₁).sub measurable_const) h₂).inter
        (measurableSet_le h₂ ((measurable_const.sub h₁).add measurable_const)))
  have hb : wiener.real (survives t a) * (2*r / √(t:ℝ)) ≤ (2*a / √(t:ℝ)) * (2*r / √(t:ℝ)) :=
    mul_le_mul_of_nonneg_right (survival_bound ht ha) (by positivity)
  refine le_trans (b := doubleWiener.real S) ?_ (le_trans (product_mass_bound hm
    (survives_open t a).measurableSet ?_) hb)
  · have hA : MeasurableSet {w : WienerPath | w ∈ survives (t+t) a ∧ a - w (t+t) ≤ r} :=
      (survives_open (t+t) a).measurableSet.inter (measurableSet_le
      (measurable_const (a := a) |>.sub (ContinuousMap.measurable_eval (t+t)))
      (measurable_const (a := r)))
    rw [← (restartAt_law t).measureReal_preimage hA.nullMeasurableSet,measureReal_def,
      measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with p hp
    rintro ⟨hx,hy⟩
    have hz := hx (t+t) le_rfl
    change a - restartAt t (p.1,p.2) (t+t) ≤ r at hy
    change restartAt t (p.1,p.2) (t+t) < a at hz
    rw [restart_above _ _ _ hp] at hy hz
    refine ⟨fun u hu => ?_,?_,?_⟩
    · simpa only [restart_below hu] using hx u (hu.trans le_self_add)
    · linarith only [hy]
    · linarith only [hz,hr]
  · intro w
    by_cases hw : w ∈ survives t a
    · rw [indicator_of_mem hw]
      have he : wiener {v : WienerPath | v t ∈ Icc (a-w t-r) (a-w t+r)} =
          gaussianReal 0 t (Icc (a-w t-r) (a-w t+r)) :=
        (DL.standardWienerPathLaw_isBrownian.hasLaw_eval t).measure_eq
          (p := fun x => x ∈ Icc (a-w t-r) (a-w t+r)) measurableSet_Icc
      have h := gaussian_short_interval (T := t) ht (a-w t) hr
      rw [measureReal_def,← he] at h
      exact le_trans (measureReal_mono (fun _ hv => hv.2)) h
    · simp [S,hw]

end StationaryHorizon
