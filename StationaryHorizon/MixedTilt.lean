import StationaryHorizon.PrefixTilt
import StationaryHorizon.QuadStationary

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

abbrev GridAbove := ℕ → ℝ × (ℕ → ℝ)

abbrev aboveLaw (z : ℝ) :=
  iidGrid ℕ ((expMeasure (1-z)).prod (iidGrid ℕ (expMeasure 1)))

abbrev mixedLaw (w z : ℝ) := (aboveLaw z).prod (iidGrid ℕ (expMeasure w))

def trimBottom (m : ℕ) (p : GridRegion) : GridAbove × GridPrefix m :=
  (p.1,fun i => p.2 i.val)

def padBottom (m : ℕ) (p : GridAbove × GridPrefix m) : GridRegion :=
  (p.1,fun i => if h : i ∈ Finset.range m then p.2 ⟨i,h⟩ else 0)

theorem trim_bottom_law (m : ℕ) {w z : ℝ} (hw : 0 < w) (hz : z < 1) :
    MeasurePreserving (trimBottom m) (mixedLaw w z) ((aboveLaw z).prod (prefixLaw m w)) := by
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr hz)
  have := isProbabilityMeasure_expMeasure hw
  exact (MeasurePreserving.id _).prod (grid_prefix_law hw m)

theorem pad_bottom_measurable (m : ℕ) : Measurable (padBottom m) := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ Finset.range m
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [dite_eq_right h]
    exact measurable_const

theorem quad_value_bottom {p q : GridRegion} {n m : ℕ}
    (ha : p.1 = q.1) (hb : ∀ i < m, p.2 i = q.2 i) :
    quadValue p n m = quadValue q n m := by
  induction n generalizing m with
  | zero =>
    rw [quadValue,quadValue]
    exact Finset.sum_congr rfl fun i hi => hb i (Finset.mem_range.mp hi)
  | succ n ih =>
    induction m with
    | zero => simp [quadValue,ha]
    | succ m hj =>
      rw [quadValue,quadValue,ha,ih hb,hj (fun i hi => hb i (by omega))]

theorem quad_value_pad (p : GridRegion) (n m : ℕ) :
    quadValue (padBottom m (trimBottom m p)) n m = quadValue p n m := by
  refine quad_value_bottom (p := padBottom m (trimBottom m p)) (q := p) rfl ?_
  intro i hi
  simp [padBottom,trimBottom,hi]

theorem mixed_tilt {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (ht : z < 1)
    (m : ℕ) {f : GridRegion → ℝ≥0∞} (hf : Measurable f)
    (hpad : ∀ p, f (padBottom m (trimBottom m p)) = f p) :
    ∫⁻ p, f p ∂mixedLaw w z =
      ∫⁻ p, prefixTilt z w (trimBottom m p).2 * f p ∂regionLaw z := by
  have := isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
  have := isProbabilityMeasure_expMeasure hz
  have := isProbabilityMeasure_expMeasure hw
  have hm := hf.comp (pad_bottom_measurable m)
  have hd : Measurable (fun p : GridAbove × GridPrefix m => prefixTilt z w p.2) :=
    (prefix_tilt_measurable m z w).comp measurable_snd
  have hl := (trim_bottom_law m hw ht).lintegral_comp hm
  have hr := (trim_bottom_law m hz ht).lintegral_comp (hd.mul hm)
  simp only [Function.comp_apply,Pi.mul_apply,hpad] at hl hr
  rw [show regionLaw z = mixedLaw z z by rfl]
  rw [hl,hr]
  have he : prefixLaw m w = (prefixLaw m z).withDensity (prefixTilt z w) :=
    exp_tilt_pi hz hw _
  rw [he,prod_withDensity_right (prefix_tilt_measurable m z w)]
  exact lintegral_withDensity_eq_lintegral_mul _ hd hm

end

end StationaryHorizon
