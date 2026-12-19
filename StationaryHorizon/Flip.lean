import StationaryHorizon.LandscapeTransport
import StationaryHorizon.LandscapeBound
import PathLaws.LastPassage.HeadlineSheetSymmetries

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.BrownianBridgeGibbs Set

namespace StationaryHorizon

noncomputable section

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0))

variable {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}

theorem sheet_symmetries (hσ : IsAirySheet σ) :
    (∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure) ∧
      σ.toMeasure.map airySheetReflection = σ.toMeasure := by
  obtain ⟨L,hL,_⟩ := rescaledMelon_actual_padded_path_limit paddedLaw (fun _ => rfl)
  exact airySheet_actual_symmetries_of_deps airySheet_brownian_environment_exists
    airySheet_actual_exists_and_tendsto L hL σ ((isAirySheet_iff_actual L hL σ).mp hσ)

abbrev LandscapeDomain := {p : Fin 4 → ℝ // p 2 < p 3}

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

def flipPoint : C(LandscapeDomain, LandscapeDomain) :=
  ⟨fun p => continuumMetricPoint (-p.val 1) (-p.val 0) (-p.val 3) (-p.val 2)
    (neg_lt_neg p.property), by
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> exact ((continuous_apply _).comp continuous_subtype_val).neg⟩

theorem flipPoint_twice (p : LandscapeDomain) : flipPoint (flipPoint p) = p := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [flipPoint,continuumMetricPoint]

def flipField : LandscapeField ≃ᵐ LandscapeField where
  toFun g := g.comp flipPoint
  invFun g := g.comp flipPoint
  left_inv g := ContinuousMap.ext fun p => congrArg g (flipPoint_twice p)
  right_inv g := ContinuousMap.ext fun p => congrArg g (flipPoint_twice p)
  measurable_toFun := ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval (flipPoint p)
  measurable_invFun := ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval (flipPoint p)

theorem flip_value (g : LandscapeField) {s t : ℝ} (h : s < t) (x y : ℝ) :
    landscapeValue (flipField g) x s y t = landscapeValue g (-y) (-t) (-x) (-s) := by
  rw [landscapeValue_eq _ h,landscapeValue_eq _ (neg_lt_neg h)]
  rfl

theorem flip_metric (g : LandscapeField) (h : MetricComposition (landscapeValue g)) :
    MetricComposition (landscapeValue (flipField g)) := by
  intro x y s r t hsr hrt
  simp_rw [flip_value g hsr,flip_value g hrt,flip_value g (hsr.trans hrt)]
  obtain ⟨⟨z,hz⟩,hu⟩ := h (-y) (-x) (-t) (-r) (-s) (neg_lt_neg hrt) (neg_lt_neg hsr)
  constructor
  · exact ⟨-z,by dsimp only; rw [neg_neg,add_comm]; exact hz⟩
  · rintro _ ⟨z,rfl⟩
    dsimp only
    rw [add_comm]
    exact hu (mem_range_self (-z))

theorem scaled_sheet_congr {d e : ℝ} (hd : 0 < d) (he : 0 < e) (h : d = e) :
    σ.toMeasure.map (continuumLandscapeScaleSheet d hd) =
    σ.toMeasure.map (continuumLandscapeScaleSheet e he) := by
  subst e
  rfl

/-- Simultaneous reversal of space and time. -/
theorem flip_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) :
    P.map flipField = P := by
  refine landscape_transport h flipField (fun _ t => -t) (fun s _ => -s)
    (fun _ _ h => neg_lt_neg h) ?_ (fun _ _ _ => airySheetReflection) ?_ ?_ ?_ flip_metric
  · intro s t u v _ _ hd
    exact hd.elim (fun h => Or.inr (neg_le_neg h)) (fun h => Or.inl (neg_le_neg h))
  · intro s t hst
    exact ContinuousMap.measurable_iff_eval.mpr fun p =>
      ContinuousMap.measurable_eval (-p.2,-p.1)
  · intro s t hst g
    ext p
    rfl
  · intro s t hst
    rw [landscapeSheet_reflection_scaled_law σ (sheet_symmetries hσ).2]
    exact scaled_sheet_congr _ _ (show -s - -t = t - s by ring)

end
end StationaryHorizon
