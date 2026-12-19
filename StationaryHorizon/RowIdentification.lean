import StationaryHorizon.RowSubsequence
import StationaryHorizon.UnitSheetLimit
import PathLaws.Measure.FiniteEvaluationExt

open PathLaws PathLaws.DL PathLaws.DL.Draft MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance (μ : Measure RowEnvironment) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ = 1; exact measure_univ⟩

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

variable {μ : Measure RowEnvironment} [IsProbabilityMeasure μ]
    {P D : ProbabilityMeasure LandscapeField} {φ : ℕ → ℕ}

theorem RowFiniteLimit.scaled (hl : RowFiniteLimit μ P φ) (hφ : StrictMono φ)
    {m : ℕ} (z : Fin m → X) :
    TendstoInDistribution (fun n (W : RowEnvironment) j => scaledRows W (φ n)
      ((z j).1 0) ((z j).1 2) ((z j).1 1) ((z j).1 3))
      atTop (fun g : LandscapeField => fun j => g (z j)) (fun _ => μ) P.toMeasure := by
  let Y (n : ℕ) (W : RowEnvironment) := fun j => scaledRows W (φ n)
    ((z j).1 0) ((z j).1 2) ((z j).1 1) ((z j).1 3)
  have hm (n : ℕ) : Measurable (Y n) :=
    (continuous_pi fun j => continuous_scaledRows _ _ _ _ _).measurable
  have ht := hl m z
  refine ⟨fun n => (hm n).aemeasurable,ht.aemeasurable_limit,?_⟩
  apply ht.tendsto.congr'
  filter_upwards [hφ.tendsto_atTop.eventually (finiteRows_eventually z)] with n hn
  apply Subtype.ext
  change μ.completion.map (fun W : NullMeasurableSpace RowEnvironment μ =>
    brownianFiniteContinuumEvaluation readRows z (φ n) W) = μ.map (Y n)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) hA, Measure.map_apply (hm n) hA]
  change μ {W | brownianFiniteContinuumEvaluation readRows z (φ n) W ∈ A} = _
  apply congrArg μ
  ext W
  exact iff_of_eq (congrArg (fun f => f ∈ A) (hn W))

theorem RowFiniteLimit.slab (hl : RowFiniteLimit μ P φ) (hφ : StrictMono φ)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ) (hi : iIndepFun readRows μ)
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} (hs : IsAirySheet σ)
    (s t : ℝ) (hst : s < t) :
    P.toMeasure.map (continuumLandscapeSlab s t hst) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (t-s) (sub_pos.mpr hst)) := by
  have hm : Measurable (continuumLandscapeScaleSheet (t-s) (sub_pos.mpr hst)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  apply IdentDistrib.map_eq
  apply identDistrib_continuous_of_fin_eval (measurable_slab hst).aemeasurable hm.aemeasurable
  intro m p
  have hc := scaledRows_slab_limit hw hi hs (fun i => (p i).1) (fun i => (p i).2) hst
  have hf := hl.scaled hφ (fun i => continuumMetricPoint (p i).1 (p i).2 s t hst)
  refine ⟨hf.aemeasurable_limit,hc.aemeasurable_limit,?_⟩
  exact tendstoInDistribution_unique _ hf
    ⟨fun n => hc.forall_aemeasurable (φ n), hc.aemeasurable_limit, hc.tendsto.comp hφ.tendsto_atTop⟩

/-- The joint laws of the Brownian interpolants on the countable cover
converge along a subsequence to the restrictions of the given landscape. -/
theorem interpolantLaw_subseq (hd : IsDirectedLandscapeLaw D)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ) (hi : iIndepFun readRows μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => interpolantLaw hw (φ n)) atTop (𝓝 (D.map physicalRestrictions)) := by
  obtain ⟨σ,hs,hD⟩ := hd
  obtain ⟨P,φ,hφ,ht,hf⟩ := row_finite_subseq hw hi
  have hP : IsContinuumLandscapeLaw σ P :=
    ⟨hf.slab hφ hw hi hs, hf.independent hw hi hφ, hf.metric hw hi hφ⟩
  have he := continuumLandscapeLawInterface_unique σ P D hP hD
  subst P
  exact ⟨φ,hφ,ht⟩

end
end StationaryHorizon
