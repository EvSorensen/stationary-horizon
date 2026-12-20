module

public import StationaryHorizon.AllDirections
public import StationaryHorizon.Quadrangle
public import StationaryHorizon.DOVClock
public import HorizonDOV.PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
public import HorizonDOV.PathLaws.LastPassage.HeadlineSheetOnePointTail
public import HorizonDOV.PathLaws.LastPassage.HeadlineSheetIdentification
public import HorizonDOV.PathLaws.LastPassage.AirySheetQuadrangleLimit

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.BrownianBridgeGibbs PathLaws.Queues

namespace StationaryHorizon

theorem preliminary_formula (k : ℕ) (f : RowProfiles k) (x y : ℝ)
    (h : start (sheetScale k) x ≤ endpoint (sheetScale k) y) :
    preliminaryAirySheet f (x,y) = sheetScale k *
      (lastPassage f ⟨(start (sheetScale k) x, endpoint (sheetScale k) y), h⟩ -
       2*(sheetScale k)^3 - 2*(y-x)*sheetScale k) := by
  let N : ℕ+ := ⟨k+1, Nat.succ_pos k⟩
  have hc : (N : ℝ) = (k : ℝ) + 1 := by
    change ((k + 1 : ℕ) : ℝ) = _
    simp
  have hx : airySheetPhysicalStart N x = start (sheetScale k) x := by
    rw [start_sheetScale, airySheetPhysicalStart, hc]
  have hy : rescaledMelonTime N y = endpoint (sheetScale k) y := by
    rw [endpoint_sheetScale, rescaledMelonTime, hc]
  have hs : rescaledMelonScale N = sheetScale k := by rw [rescaledMelonScale, hc]; rfl
  have hxy := hx.le.trans (h.trans hy.ge)
  have he : (⟨(airySheetPhysicalStart N x, rescaledMelonTime N y), hxy⟩ : TimeInterval) =
      ⟨(start (sheetScale k) x, endpoint (sheetScale k) y), h⟩ := Subtype.ext (Prod.ext hx hy)
  have hp := preliminaryAirySheet_apply f x y hxy
  dsimp only at hp
  rw [hp, he, hs, hc, sheetScale_cube]

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0))

theorem sheet_approximation_exists (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    ∃ π : ProbabilityMeasure AirySheetCouplingSpace, π.map Prod.fst = σ ∧
      SheetApproximation π.toMeasure Prod.fst (fun k w => preliminaryAirySheet (w.2 k))
        (fun k w => w.2 k) sheetScale := by
  obtain ⟨τ, _, hu, π, hp, hw, _, he⟩ := airySheet_exists_unique_and_coupling
  have hf := hp.trans (hu σ hσ).symm
  refine ⟨π, hf, sheetScale_tendsto, measurable_fst, fun k =>
    (measurable_pi_apply k).comp measurable_snd, fun k => (hw k).1, fun k => (hw k).2,
    fun k w => preliminary_formula k (w.2 k), he, ?_⟩
  obtain ⟨P, hP, _, hr⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedLaw
    (fun _ => ProbabilityMeasure.toMeasure_map _)
  obtain ⟨C, d, _, hd, ht⟩ := airySheet_absolute_tail P hr σ
    ((isAirySheet_iff_actual P hP σ).mp hσ)
  refine ⟨2*C, d, hd, fun x y u hu => ?_⟩
  have ht' := ht x y u hu
  have hm : MeasurableSet {f : C(ℝ × ℝ, ℝ) | u < |f (x,y) + (x-y)^2|} :=
    measurableSet_lt measurable_const ((ContinuousMap.measurable_eval (x,y)).add_const _).abs
  rw [← hf, ProbabilityMeasure.toMeasure_map, Measure.real, Measure.map_apply measurable_fst hm] at ht'
  exact ht'

theorem preliminary_ordered {π : ProbabilityMeasure AirySheetCouplingSpace}
    (h : SheetApproximation π.toMeasure Prod.fst (fun k w => preliminaryAirySheet (w.2 k))
      (fun k w => w.2 k) sheetScale) :
    ∀ᵐ w ∂π.toMeasure, OrderedSheet w.1 := by
  refine coupled_quadrangle h.error ?_
  intro a b x y hab hxy
  exact (eventually_preliminaryAirySheet_quadrangle a b x y hab hxy).mono
    fun k hk w => hk (w.2 k)

theorem airySheet_ordered (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    ∀ᵐ f ∂σ.toMeasure, OrderedSheet f := by
  obtain ⟨π,hp,h⟩ := sheet_approximation_exists σ hσ
  rw [← hp,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff measurable_fst.aemeasurable measurableSet_orderedSheet).mpr
    (preliminary_ordered h)

theorem airySheet_invariance {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    {t : ℝ} (ht : 0 < t)
    {T : Ω → C(ℝ × ℝ, ℝ)} {G : Ω → ℝ → PinnedPath}
    (hm : Measurable T)
    (hl : HasLaw T (σ.toMeasure.map (rescaleSheet (t^(-(2:ℝ)/3)) (t^((1:ℝ)/3)))) Q)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun T G Q) :
    ∃ Y : Ω → Cadlag.CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun d => (G ω d).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ d : ℝ, HasSheetMax (T ω) (G ω d) ∧
        ∀ x : ℝ, (Y ω).val d x = sheetHeight (T ω) (G ω d) x - sheetHeight (T ω) (G ω d) 0 := by
  obtain ⟨π, hp, h⟩ := sheet_approximation_exists σ hσ
  have hq := preliminary_ordered h
  have hscale : (t^((1:ℝ)/3))^2 * t^(-(2:ℝ)/3) = 1 := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    norm_num
  rw [← hp, ProbabilityMeasure.toMeasure_map] at hl
  exact h.stationary_cadlag hq (by positivity) (by positivity) hscale hm hl hg hd ha hi

end StationaryHorizon
