import StationaryHorizon.Dilate

open MeasureTheory ProbabilityTheory PathLaws.DL Real

namespace StationaryHorizon

noncomputable section

variable {q d : ℝ} {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure LandscapeField}

theorem dilate_sheet (hq : 0 < q) (hd : 0 < d) :
    rescaleSheet (q^2)⁻¹ q ∘ continuumLandscapeScaleSheet (d/q^3) (by positivity) =
      continuumLandscapeScaleSheet d hd := by
  have h₁ : (q^3)^((1:ℝ)/3) = q := by
    rw [← rpow_natCast_mul hq.le]
    norm_num
  have h₂ : (q^3)^(-(2:ℝ)/3) = (q^2)⁻¹ := by
    rw [← rpow_natCast_mul hq.le,show ((3:ℕ):ℝ)*(-2/3) = -2 by norm_num,rpow_neg hq.le]
    norm_num
  have hxy (x : ℝ) : (d/q^3)^(-(2:ℝ)/3) * ((q^2)⁻¹ * x) = d^(-(2:ℝ)/3)*x := by
    rw [div_rpow hd.le (by positivity),h₂,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [scaleSheet_eq,scaleSheet_eq]
  ext f p
  simp only [Function.comp_apply,rescaleSheet,ContinuousMap.coe_mk,hxy]
  rw [← mul_assoc,div_rpow hd.le (by positivity),h₁,mul_div_cancel₀ _ hq.ne']

/-- Lemma B.1(iv), with the coordinate scaling given by dilate_value. -/
theorem dilate_law (h : IsContinuumLandscapeLaw σ P) (hq : 0 < q) :
    P.map (dilateField hq) = P := by
  have hq' : 0 < q^3 := by positivity
  refine landscape_transport h (dilateField hq) (fun s _ => s/q^3) (fun _ t => t/q^3)
    (fun _ _ h => div_lt_div_of_pos_right h hq') ?_
    (fun _ _ _ => rescaleSheet (q^2)⁻¹ q)
    (fun _ _ _ => measurable_rescaleSheet _ _) ?_ ?_ (dilate_metric hq)
  · intro s t u v _ _ hd
    exact hd.imp (fun h => div_le_div_of_nonneg_right h hq'.le)
      (fun h => div_le_div_of_nonneg_right h hq'.le)
  · intro s t hst g
    ext p
    change q * g (continuumMetricPoint (p.1/q^2) (p.2/q^2) (s/q^3) (t/q^3)
      (div_lt_div_of_pos_right hst hq')) = q * g (continuumMetricPoint ((q^2)⁻¹*p.1)
        ((q^2)⁻¹*p.2) (s/q^3) (t/q^3) (div_lt_div_of_pos_right hst hq'))
    rw [div_eq_inv_mul p.1,div_eq_inv_mul p.2]
  · intro s t hst
    have hd := sub_pos.mpr hst
    have hm : Measurable (continuumLandscapeScaleSheet ((t-s)/q^3) (by positivity)) := by
      rw [scaleSheet_eq]
      exact measurable_rescaleSheet _ _
    rw [scaled_sheet_congr (σ := σ) _ (div_pos hd hq') (sub_div t s _).symm,
      Measure.map_map (measurable_rescaleSheet _ _) hm,dilate_sheet hq hd]

end
end StationaryHorizon
