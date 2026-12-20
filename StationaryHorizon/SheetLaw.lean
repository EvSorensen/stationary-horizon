module

public import StationaryHorizon.SheetTransfer
public import StationaryHorizon.SheetPaths

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.Queues

namespace StationaryHorizon

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {L : Ω → C(ℝ × ℝ, ℝ)} {S : ℕ → Ω → C(ℝ × ℝ, ℝ)}
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}
    {n : ℕ} {a : Fin n → ℝ} {ν : Fin n → Measure PinnedPath}
    [∀ i, IsProbabilityMeasure (ν i)]

/-- The auxiliary coupling does not have to be defined on the probability
space carrying the actual sheet and initial horizon. -/
theorem SheetApproximation.stationary_of_law (h : SheetApproximation P L S W s)
    (ha : StrictMono a)
    (hν : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ν i) 2 (2*a i))
    (hq : ∀ᵐ ω ∂P, OrderedSheet (L ω))
    {X : Ω' → SheetInput n} (hX : HasLaw X ((P.map L).prod (profileLaw ν)) Q) :
    SheetStationary Q X := by
  have hp : HasLaw Prod.snd (profileLaw ν) (P.prod (profileLaw ν)) := measurePreserving_snd.hasLaw
  have hf : MeasurePreserving Prod.fst (P.prod (profileLaw ν)) P := measurePreserving_fst
  have hl : MeasurePreserving L P (P.map L) := ⟨h.measurable, rfl⟩
  have hpair := (hl.prod (MeasurePreserving.id (profileLaw ν))).hasLaw
  obtain ⟨U, hU, he⟩ := h.stationary_paths ha hν hq
  have hs : SheetStationary (P.prod (profileLaw ν)) (fun w => (L w.1, w.2)) :=
    ⟨U, hU.identDistrib hp, he⟩
  exact hs.transfer (hf.quasiMeasurePreserving.ae hq) (hpair.identDistrib hX)

end StationaryHorizon
