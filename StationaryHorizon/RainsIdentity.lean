import StationaryHorizon.MixedTilt

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace StationaryHorizon

noncomputable section

/-- In a stationary rectangle the difference between the last and
first rows is a sum of n independent vertical increments. -/
theorem stationary_column_mgf {w z : ℝ} (hw : w < 1) (hz : 0 < z) (ht : z < 1)
    (n m : ℕ) :
    ∫⁻ p, ENNReal.ofReal (exp ((w-z) * (quadValue p n m - quadValue p 0 m))) ∂regionLaw z =
      ENNReal.ofReal (((1-z)/(1-w))^n) := by
  have hq := quadrant_input_law hz ht 0
  have hv := (grid_prefix_law (sub_pos.mpr ht) n).comp (vertical_law hz ht (0+m))
  let f (p : GridRegion) :=
    ENNReal.ofReal (exp ((w-z) * (quadValue p n m - quadValue p 0 m)))
  let g (x : GridPrefix n) := ENNReal.ofReal (exp (((1-z)-(1-w)) * ∑ i, x i))
  have hf : Measurable f :=
    (measurable_const.mul ((measurable_quadValue n m).sub
      (measurable_quadValue 0 m))).exp.ennreal_ofReal
  have hg : Measurable g := by unfold g; fun_prop
  rw [← prefix_mgf (sub_pos.mpr ht) (sub_pos.mpr hw) n,← hq.lintegral_comp hf,
    ← hv.lintegral_comp hg]
  apply lintegral_congr_ae
  filter_upwards [grid_regular_ae hz ht] with p hp
  have hr := hp _ (grid_primitive_diff p.2)
  change f (quadrantInput 0 p) =
    g (fun i : Finset.range n => verticalGrid (0+m) p i.val)
  unfold f g
  rw [quad_column_sum p (grid_primitive_diff p.2) hr,prefix_sum_eq,
    show (1-z)-(1-w) = w-z by ring]

/-- Exponential last-passage moment identity, in the normalization of
Emrah, Janjigian and Seppäläinen, Proposition 2.1. -/
theorem mixed_mgf {w z : ℝ} (hw : 0 < w) (hw' : w < 1) (hz : 0 < z) (ht : z < 1)
    (n m : ℕ) :
    ∫⁻ p, ENNReal.ofReal (exp ((w-z) * quadValue p n m)) ∂mixedLaw w z =
      ENNReal.ofReal ((w/z)^m * ((1-z)/(1-w))^n) := by
  let f (p : GridRegion) := ENNReal.ofReal (exp ((w-z) * quadValue p n m))
  have hf : Measurable f :=
    (measurable_const.mul (measurable_quadValue n m)).exp.ennreal_ofReal
  have he (p : GridRegion) : prefixTilt z w (trimBottom m p).2 * f p =
      ENNReal.ofReal ((w/z)^m) *
        ENNReal.ofReal (exp ((w-z) * (quadValue p n m - quadValue p 0 m))) := by
    unfold f
    rw [prefix_tilt_eq hz hw,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),quadValue,mul_assoc,← exp_add]
    simp only [trimBottom,prefix_sum_eq]
    congr 3
    ring
  rw [mixed_tilt hw hz ht m hf (fun p => by unfold f; rw [quad_value_pad])]
  simp_rw [he]
  rw [lintegral_const_mul _ (show Measurable (fun p =>
      ENNReal.ofReal (exp ((w-z) * (quadValue p n m - quadValue p 0 m)))) from
      (measurable_const.mul ((measurable_quadValue n m).sub
        (measurable_quadValue 0 m))).exp.ennreal_ofReal),
    stationary_column_mgf hw' hz ht,ENNReal.ofReal_mul (by positivity)]

end

end StationaryHorizon
