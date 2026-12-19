import StationaryHorizon.UnitRows
import PathLaws.LastPassage.FiniteEndpointContinuity

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedMelon" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0))

variable {μ : Measure RowEnvironment} [IsProbabilityMeasure μ]
    {σ : ProbabilityMeasure Sheet}

theorem unitRows_limit (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (hi : iIndepFun readRows μ) (hs : IsAirySheet σ) :
    TendstoInDistribution unitRows atTop id (fun _ => μ) σ.toMeasure := by
  obtain ⟨P,hP,_,_⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedMelon
    (fun _ => ProbabilityMeasure.toMeasure_map _)
  obtain ⟨τ,_,hu,ht⟩ := airySheet_actual_exists_and_tendsto
    (⟨μ,inferInstance⟩ : ProbabilityMeasure RowEnvironment) hw hi P hP
  have hτσ := hu σ ((isAirySheet_iff_actual P hP σ).mp hs)
  subst τ
  let U (n : ℕ) (W : RowEnvironment) := preliminaryAirySheet (sheetBrownianRows n W)
  have hU : TendstoInDistribution U atTop id (fun _ => μ) σ.toMeasure := by
    refine ⟨fun n => (continuous_preliminaryAirySheet.comp
      (continuous_sheetBrownianRows n)).measurable.aemeasurable, aemeasurable_id, ?_⟩
    simp only [Measure.map_id]
    exact ht
  have h := (brownian_fixed_slab_pair_deterministic μ σ.toMeasure U id
    unitParameters _ hU unitParameters_tendsto).continuous_comp continuous_changeUnit
  apply h.congr
  · exact fun _ => .of_forall fun _ => rfl
  · filter_upwards with f
    ext z
    simp [changeUnit]

theorem continuous_rowLPP (i j : ℤ) (x y : ℝ) :
    Continuous (fun W => rowLPP W i x j y) := by
  by_cases h : x ≤ y
  · have hb : Continuous (fun W => blockRows W i (j-i).toNat) :=
      continuous_pi fun _ => continuous_apply _
    simpa only [Function.comp_def, rowLPP, dite_eq_left h] using
      continuous_lastPassage.comp (hb.prodMk (continuous_const (y := (⟨(x,y),h⟩ : TimeInterval))))
  · simp only [rowLPP, dite_eq_right h]
    exact continuous_const

theorem continuous_scaledRows (n x s y t : ℝ) :
    Continuous (fun W => scaledRows W n x s y t) :=
  continuous_const.mul ((continuous_rowLPP _ _ _ _).sub continuous_const)

/-- Recover the scaled Airy sheet finite-dimensional law on an arbitrary
fixed time interval using the upstream Brownian affine change of clocks. -/
theorem scaledRows_slab_limit (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ)
    (hi : iIndepFun readRows μ) (hs : IsAirySheet σ)
    {m : ℕ} (x y : Fin m → ℝ) {s t : ℝ} (hst : s < t) :
    TendstoInDistribution (fun (n : ℕ) (W : RowEnvironment) i => scaledRows W n (x i) s (y i) t)
      atTop (fun f i => continuumLandscapeScaleSheet (t-s) (sub_pos.mpr hst) f (x i,y i))
      (fun _ => μ) σ.toMeasure := by
  refine brownian_fixed_slab_marginal_limit μ σ.toMeasure readRows hw hi unitRows id
    (unitRows_limit hw hi hs) unitRows_readout x y s t hst _
    (fun n => (continuous_pi fun i => continuous_scaledRows _ _ _ _ _).measurable.aemeasurable) ?_
  intro n hn hd ho W i
  exact scaledRows_readout readRows W hn hst (by omega) (ho i)

end
end StationaryHorizon
