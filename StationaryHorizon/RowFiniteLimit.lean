import StationaryHorizon.RectangleCover
import StationaryHorizon.RowError
import PathLaws.LastPassage.BrownianContinuumLimitMetricComposition

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

local instance (μ : Measure RowEnvironment) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ = 1; exact measure_univ⟩

variable {μ : Measure RowEnvironment} [IsProbabilityMeasure μ]
    {P : ProbabilityMeasure LandscapeField} {φ : ℕ → ℕ}

def RowFiniteLimit (μ : Measure RowEnvironment) [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure LandscapeField) (φ : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (z : Fin m → X),
    TendstoInDistribution (fun n (W : NullMeasurableSpace RowEnvironment μ) =>
      brownianFiniteContinuumEvaluation readRows z (φ n) W)
      atTop (fun g : LandscapeField => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure

theorem RowFiniteLimit.metric (hl : RowFiniteLimit μ P φ)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (hi : iIndepFun readRows μ) (hφ : StrictMono φ) :
    ∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∀ z : ℝ, g (continuumMetricPoint x z t r htr) +
        g (continuumMetricPoint z y r s hrs) ≤
        g (continuumMetricPoint x y t s (htr.trans hrs))) ∧
      ∃ z : ℝ, g (continuumMetricPoint x z t r htr) +
        g (continuumMetricPoint z y r s hrs) =
        g (continuumMetricPoint x y t s (htr.trans hrs)) := by
  filter_upwards [brownian_limit_metric_composition μ readRows hw hi P φ hφ hl] with g hg
  intro x y t r s htr hrs
  obtain ⟨z,hz,he⟩ := hg x y t r s htr hrs
  exact ⟨fun w => (hz w).trans he.ge, z, he.symm⟩

/-- Keep the same subsequence throughout. Use the upstream independence
argument first on separated finite blocks and then on closed time slabs. -/
theorem RowFiniteLimit.independent (hl : RowFiniteLimit μ P φ)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (hi : iIndepFun readRows μ) (hφ : StrictMono φ)
    (k : ℕ) (t s : Fin k → ℝ) (hts : ∀ i, t i < s i)
    (hsep : ∀ i j, i ≠ j → s i ≤ t j ∨ s j ≤ t i) :
    iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (hts i) g) P.toMeasure := by
  have hstrict := brownian_limit_strict_slab_finite_law_of_block_limit μ readRows hw hi P φ hφ
    (by
      intro ι _ N z
      have h := (hl _ (slabEvaluationPoints N z)).continuous_comp
        (continuous_slabEvaluationRearrange N)
      apply h.congr
      · exact fun _ => .of_forall fun _ => rfl
      · exact .of_forall fun g => slabEvaluationPoints_rearrange N z g)
  let c (i : Fin k) : C(ℝ × ℝ,X) :=
    ⟨fun p => continuumMetricPoint p.1 p.2 (t i) (s i) (hts i), by
      unfold continuumMetricPoint
      apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      fin_cases j <;> simp <;> fun_prop⟩
  refine slab_continuous_fields_independent P (fun _ => ℝ × ℝ) c
    (slab_evaluation_process_independent P ?_ (fun _ => ℝ × ℝ) (fun i => c i)
      t s (fun _ _ => le_rfl) (fun _ _ => le_rfl) hsep)
  intro ι _ N z a b hat hsb hs
  exact slab_finite_law_including_empty_blocks P hstrict N z a b hat hsb hs

end
end StationaryHorizon
