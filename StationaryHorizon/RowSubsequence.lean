import StationaryHorizon.RowFiniteLimit
import StationaryHorizon.StripComparison

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance (i : StrictTimeRectangleIndex) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

variable {μ : Measure RowEnvironment} [IsProbabilityMeasure μ]

def interpolantLaw (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (n : ℕ) : ProbabilityMeasure BoxPaths :=
  brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ readRows hw n

/-- Retain the interpolant limit simultaneously with the raw finite
distributions. The former is needed to couple paths, the latter to
identify the glued law. -/
theorem row_finite_subseq (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (hi : iIndepFun readRows μ) :
    ∃ (P : ProbabilityMeasure LandscapeField) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => interpolantLaw hw (φ n)) atTop (𝓝 (P.map physicalRestrictions)) ∧
      RowFiniteLimit μ P φ := by
  obtain ⟨Q,φ,hφ,ht,P,hP⟩ := brownian_global_interpolant_subseq μ readRows hw hi
  have hq : P.map physicalRestrictions = Q := Subtype.ext hP
  subst Q
  refine ⟨P,φ,hφ,ht,?_⟩
  apply brownian_continuum_finite_distributions_of_interpolant_limit μ readRows hw hi P φ hφ
  intro m z
  have he : (P.map physicalRestrictions).map (finiteRestrictionEvaluation z) =
      P.map (fun g j => g (z j)) := by
    apply Subtype.ext
    change (P.toMeasure.map physicalRestrictions).map (finiteRestrictionEvaluation z) = _
    rw [Measure.map_map (continuous_finiteRestrictionEvaluation z).measurable
      measurable_physicalRestrictions]
    rfl
  rw [← he]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (continuous_finiteRestrictionEvaluation z)

/-- The upstream finite evaluations use padding below a different cutoff
for each coordinate. All cutoffs disappear on a finite set. -/
theorem finiteRows_eventually {m : ℕ} (z : Fin m → X) :
    ∀ᶠ n : ℕ in atTop, ∀ W : RowEnvironment, brownianFiniteContinuumEvaluation readRows z n W =
      fun j => scaledRows W n ((z j).1 0) ((z j).1 2) ((z j).1 1) ((z j).1 3) := by
  have h (j : Fin m) : ∀ᶠ n : ℕ in atTop, ∀ W : RowEnvironment,
      brownianFiniteContinuumEvaluation readRows z n W j =
        scaledRows W n ((z j).1 0) ((z j).1 2) ((z j).1 1) ((z j).1 3) := by
    let i := finiteEvaluationRectangle (z j)
    let start := brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)
    have hclock (s x : ℝ) : Tendsto (fun n : ℕ => s+2*x*(n:ℝ)^(-(1:ℝ)/3)) atTop (𝓝 s) := by
      simpa only [Function.comp_def, mul_zero,add_zero,neg_div] using
        (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
          tendsto_natCast_atTop_atTop).const_mul (2*x)).const_add s
    filter_upwards [eventually_ge_atTop start, eventually_ge_atTop 1,
      (hclock _ ((z j).1 0)).eventually_lt (hclock _ ((z j).1 1)) (z j).2] with n hs hn ho
    intro W
    have hr := neg_le_neg (Int.floor_mono
      (mul_le_mul_of_nonneg_right (z j).2.le (Nat.cast_nonneg n)))
    rw [brownianFiniteContinuumEvaluation_eq_readout readRows z n j hs
      (by exact_mod_cast hn) hr ho.le]
    exact (scaledRows_readout readRows W _ _ _ _).symm
  filter_upwards [eventually_all.mpr h] with n hn
  exact fun W => funext fun j => hn j W

end
end StationaryHorizon
