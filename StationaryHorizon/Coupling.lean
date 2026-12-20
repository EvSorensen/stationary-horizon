module

public import StationaryHorizon.SheetError
public import HorizonDOV.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall

@[expose] public section

open Filter MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → C(ℝ × ℝ, ℝ)} {L : Ω → C(ℝ × ℝ, ℝ)}

/-- The DOV coupling hypothesis gives convergence on each compact window. -/
theorem coupled_sheet_convergence
    (he : AirySheetErrorsAsymptoticallySmall P (fun n ω => S n ω - L ω))
    (K : Set (ℝ × ℝ)) [CompactSpace K] :
    TendstoInMeasure P (fun n ω => (S n ω).restrict K) atTop (fun ω => (L ω).restrict K) := by
  obtain ⟨a, ha, hi, ht⟩ := he.2 K (isCompact_iff_compactSpace.mpr inferInstance)
  exact sheet_convergence ha hi ht

theorem coupled_sheet_increment
    (he : AirySheetErrorsAsymptoticallySmall P (fun n ω => S n ω - L ω)) (p q : ℝ × ℝ) :
    TendstoInMeasure P (fun n ω => S n ω q - S n ω p) atTop
      (fun ω => L ω q - L ω p) := by
  let K : Set (ℝ × ℝ) := {p, q}
  have hc : IsCompact K := (Set.finite_singleton q).insert p |>.isCompact
  let _ := isCompact_iff_compactSpace.mp hc
  exact sheet_increment_convergence (coupled_sheet_convergence he K) (by simp [K]) (by simp [K])

end StationaryHorizon
