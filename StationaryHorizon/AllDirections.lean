module

public import StationaryHorizon.SheetCadlag
public import StationaryHorizon.FamilyOrder
public import StationaryHorizon.TimeSlice

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {L : Ω → C(ℝ × ℝ, ℝ)} {S : ℕ → Ω → C(ℝ × ℝ, ℝ)}
    {W : (k : ℕ) → Ω → RowProfiles k} {s : ℕ → ℝ}

set_option maxHeartbeats 900000 in
/-- Invariance for a shared scaled slice, as equality of laws on the space
of càdlàg direction paths taking values in continuous spatial profiles. -/
theorem SheetApproximation.stationary_cadlag (h : SheetApproximation P L S W s)
    (hq : ∀ᵐ ω ∂P, OrderedSheet (L ω))
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hscale : c^2*r = 1)
    {T : Ω' → C(ℝ × ℝ, ℝ)} {G : Ω' → ℝ → PinnedPath}
    (ht : Measurable T) (hl : HasLaw T ((P.map L).map (rescaleSheet r c)) Q)
    (hg : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    (ha : HorizonLaws Q G) (hi : IndepFun T G Q) :
    ∃ Y : Ω' → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun t => (G ω t).val, hd ω⟩) Q Q ∧
      ∀ᵐ ω ∂Q, ∀ t : ℝ, HasSheetMax (T ω) (G ω t) ∧
        ∀ x : ℝ, (Y ω).val t x = sheetHeight (T ω) (G ω t) x - sheetHeight (T ω) (G ω t) 0 := by
  have hm := measurable_rescaleSheet r c
  have hl' : HasLaw (rescaleSheet r c ∘ L) ((P.map L).map (rescaleSheet r c)) P :=
    ⟨(hm.comp h.measurable).aemeasurable, (Measure.map_map hm h.measurable).symm⟩
  have hq' : ∀ᵐ ω ∂Q, OrderedSheet (T ω) :=
    (hl'.identDistrib hl).ae_snd measurableSet_orderedSheet
      (hq.mono fun _ hw => OrderedSheet.rescale hr hc hw)
  refine cadlag_stationary ht hg hd hq' (ha.order hd) ?_
  intro n a hmono
  obtain ⟨ν, hp, hb, hv⟩ := ha n a hmono
  let _ (i : Fin n) : IsProbabilityMeasure (ν i) := hp i
  refine h.stationary_scaled hmono hb hq hr hc hscale ?_
  have hi' : IndepFun T (fun ω i => G ω (a i)) Q :=
    hi.comp measurable_id (Measurable.of_eval fun i => measurable_pi_apply (a i))
  refine ⟨(ht.prodMk (Measurable.of_eval fun i => hg (a i))).aemeasurable, ?_⟩
  rw [hi'.map_prod_eq_prod_map_map ht.aemeasurable hv.aemeasurable, hl.map_eq, hv.map_eq]

end StationaryHorizon
