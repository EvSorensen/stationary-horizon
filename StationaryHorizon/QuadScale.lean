import StationaryHorizon.QuadCompare
import StationaryHorizon.MixedTilt

open ProbabilityTheory MeasureTheory

namespace StationaryHorizon

noncomputable section

abbrev unitRegion := mixedLaw 1 0

instance unitRegion_probability : IsProbabilityMeasure unitRegion := by
  unfold unitRegion mixedLaw aboveLaw
  rw [sub_zero]
  infer_instance

theorem exp_abs_div_law {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x : ℝ => |x|/r) (expMeasure 1) (expMeasure r) := by
  have hn : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le,Set.Iio_def] using expMeasure_Iio_zero 1
  refine ⟨by fun_prop,Eq.trans (Measure.map_congr ?_) (expMeasure_one_map_div hr)⟩
  filter_upwards [hn] with x hx
  rw [abs_of_nonneg hx]

theorem scale_quad_law {w z : ℝ} (hw : 0 < w) (hz : z < 1) :
    MeasurePreserving (fun p => quadScale p w z) unitRegion (mixedLaw w z) := by
  have := isProbabilityMeasure_expMeasure hw
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr hz)
  have hb : MeasurePreserving (fun x : ℕ → ℝ => fun i => |x i|/w)
      (iidGrid ℕ (expMeasure 1)) (iidGrid ℕ (expMeasure w)) := by
    refine ⟨Measurable.of_eval fun i => (exp_abs_div_law hw).measurable.comp
      (measurable_pi_apply i),?_⟩
    unfold iidGrid
    rw [Measure.infinitePi_map_pi _ (fun _ => (exp_abs_div_law hw).measurable)]
    exact congrArg Measure.infinitePi (funext fun _ => (exp_abs_div_law hw).map_eq)
  let f (p : ℝ × (ℕ → ℝ)) := (|p.1|/(1-z),p.2)
  have hf : MeasurePreserving f ((expMeasure 1).prod (iidGrid ℕ (expMeasure 1)))
      ((expMeasure (1-z)).prod (iidGrid ℕ (expMeasure 1))) :=
    (exp_abs_div_law (sub_pos.mpr hz)).prod (MeasurePreserving.id _)
  have ha : MeasurePreserving (fun x : GridAbove => fun i => f (x i))
      (aboveLaw 0) (aboveLaw z) := by
    refine ⟨Measurable.of_eval fun i => hf.measurable.comp (measurable_pi_apply i),?_⟩
    unfold aboveLaw iidGrid
    rw [sub_zero,Measure.infinitePi_map_pi _ (fun _ => hf.measurable)]
    exact congrArg Measure.infinitePi (funext fun _ => hf.map_eq)
  have : IsProbabilityMeasure (aboveLaw 0) := by
    unfold aboveLaw
    rw [sub_zero]
    infer_instance
  exact ha.prod hb

end

end StationaryHorizon
