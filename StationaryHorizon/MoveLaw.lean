import StationaryHorizon.Move

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}

/-- Lemma B.1(i) and (ii) together. Taking c = 0 gives space-time
stationarity. Taking a = b = 0 gives skew stationarity. -/
theorem move_law (hσ : IsAirySheet σ) (h : IsContinuumLandscapeLaw σ P) (a b c : ℝ) :
    P.map (moveField a b c) = P := by
  have hdiag : ∀ x, σ.toMeasure.map (airySheet_diagonalShift x) = σ.toMeasure := by
    obtain ⟨_,_,hs⟩ := hσ
    exact hs.1
  refine landscape_transport h (moveField a b c) (fun s _ => s+b) (fun _ t => t+b)
    (fun _ _ h => add_lt_add_left h b) ?_
    (fun s t hst => landscapeSheetShift (t-s) (sub_pos.mpr hst) (a+c*s) (a+c*t))
    ?_ ?_ ?_ (move_metric a b c)
  · intro s t u v _ _ hd
    exact hd.imp (fun h => add_le_add_left h b) (fun h => add_le_add_left h b)
  · intro s t hst
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact (ContinuousMap.measurable_eval _).add measurable_const
  · intro s t hst g
    ext p
    let z := g (continuumMetricPoint (p.1+(a+c*s)) (p.2+(a+c*t)) (s+b) (t+b)
      (add_lt_add_left hst b))
    change z + (2*c*(p.2-p.1)+c^2*(t-s)) = z +
      (2*(p.2-p.1)*(a+c*t-(a+c*s))+(a+c*t-(a+c*s))^2)/(t-s)
    congr 1
    have hd := (sub_pos.mpr hst).ne'
    field_simp
    ring
  · intro s t hst
    rw [scaled_sheet_congr (σ := σ) _ (sub_pos.mpr hst) (show t+b-(s+b) = t-s by ring)]
    exact landscapeSheetShift_scaled_law σ hdiag (sheet_symmetries hσ).1 _ _ _ _

end
end StationaryHorizon
