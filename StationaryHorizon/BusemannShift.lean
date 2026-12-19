import StationaryHorizon.SignedRegularity

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField} {g : LandscapeField} {d : ℝ}

theorem translate_preserving (hp : IsDirectedLandscapeLaw P) (r : SpaceTimePoint) :
    MeasurePreserving (moveField r.1 r.2 0) P.toMeasure P.toMeasure := by
  obtain ⟨σ,hσ,h⟩ := hp
  exact ⟨(moveField _ _ _).measurable,congrArg ProbabilityMeasure.toMeasure
    (move_law hσ h r.1 r.2 0)⟩

theorem translated_target (r p : SpaceTimePoint) (u d : ℝ) (hp : p.2 < u) :
    targetValue (landscapeValue (moveField r.1 r.2 0 g)) u d p =
      landscapeValue g (p+r).1 (p+r).2 (u*d+r.1) (u+r.2) := by
  simpa [targetValue,moveField] using move_value r.1 r.2 0 g hp p.1 (u*d)

theorem Stabilizes.translate (h : Stabilizes (landscapeValue g) d) (r p q : SpaceTimePoint) :
    rayGap (landscapeValue (moveField r.1 r.2 0 g)) d p q =
      rayGap (landscapeValue g) d (p+r) (q+r) := by
  let a := ‖p+r‖+‖q+r‖+1
  have hp : inBox a (p+r) := inBox_iff.mpr (by unfold a; linarith [norm_nonneg (q+r)])
  have hq : inBox a (q+r) := inBox_iff.mpr (by unfold a; linarith [norm_nonneg (p+r)])
  obtain ⟨ε,he,hu⟩ := h a (by unfold a; positivity)
  have ht : Tendsto (fun u : ℝ => u+r.2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply rayGap_eq
  filter_upwards [ht.eventually hu,ht.eventually (eventually_gt_atTop 0),
    cone_coordinate_change ‖r‖ d he,eventually_gt_atTop p.2,eventually_gt_atTop q.2]
    with u hw hU hc hp' hq'
  have hr : inBox ‖r‖ r := inBox_iff.mpr le_rfl
  have hv := (hc (-r.1) (-r.2) d (by rw [abs_neg]; exact hr.1)
    (by rw [abs_neg]; exact hr.2) (by rw [sub_self,abs_zero]; positivity)).2
  rw [sub_neg_eq_add,sub_neg_eq_add] at hv
  have heq := hw _ hv (p+r) (q+r) hp hq
  simp only [targetValue,mul_div_cancel₀ _ hU.ne'] at heq
  rw [translated_target r p u d hp',translated_target r q u d hq']
  exact heq

/-- On the same event, every space-time translation intertwines both
signed Busemann functions, including at random directions. -/
theorem BusemannEvent.translate (h : BusemannEvent g) (r : SpaceTimePoint) (d : ℝ)
    (σ : BusemannSide) (p q : SpaceTimePoint) :
    busemann (landscapeValue (moveField r.1 r.2 0 g)) d σ p q =
      busemann (landscapeValue g) d σ (p+r) (q+r) := by
  unfold busemann
  exact congrArg (fun f : ℕ → ℝ => limsup f atTop)
    (funext fun k => (h.stable (σ.seq d k)).translate r p q)

end
end StationaryHorizon
