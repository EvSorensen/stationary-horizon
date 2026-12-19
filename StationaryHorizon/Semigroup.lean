import StationaryHorizon.StateUpdate

open MeasureTheory PathLaws PathLaws.DL

namespace StationaryHorizon

noncomputable section

theorem evolve_composition {L : ℝ → ℝ → ℝ → ℝ → ℝ} {s r t c : ℝ}
    (hm : MetricComposition L) (hsr : s < r) (hrt : r < t)
    {f g : ℝ → EReal} (h₁ : HasExits L f s r) (h₂ : HasExits L f s t)
    (h₃ : HasExits L g r t)
    (he : ∀ z, g z = ((evolve L f s r z - c : ℝ) : EReal)) (y : ℝ) :
    evolve L g r t y = evolve L f s t y - c := by
  obtain ⟨x,hx⟩ := h₂ y
  obtain ⟨z,hz⟩ := h₃ y
  obtain ⟨a,ha,hv,hu⟩ := value_at_exit hx
  obtain ⟨b,hb,hw,hl⟩ := value_at_exit hz
  have hb' := EReal.coe_eq_coe_iff.mp (hb.symm.trans (he z))
  unfold evolve at *
  apply le_antisymm
  · obtain ⟨u,huz⟩ := h₁ z
    obtain ⟨d,hd,hval,_⟩ := value_at_exit huz
    have hle := (hm u y s r t hsr hrt).2 (Set.mem_range_self z)
    change L u s z r + L z r y t ≤ L u s y t at hle
    linarith only [hle,hu u d hd.ge,hval,hb',hw]
  · obtain ⟨w,hwe⟩ := (hm x y s r t hsr hrt).1
    obtain ⟨u,huw⟩ := h₁ w
    obtain ⟨_,_,_,hlo⟩ := value_at_exit huw
    dsimp only at hwe
    linarith only [hwe,hv,hlo x a ha.ge,hl w _ (he w).ge]

structure RegularLandscape (g : LandscapeField) : Prop where
  metric : MetricComposition (landscapeValue g)
  ordered : Quadrangle (landscapeValue g)
  bound : ∃ C, GlobalParabolicBound (landscapeValue g) C

open Classical in
def yFlow (g : LandscapeField) (u : YState) (s t : ℝ) : YState :=
  if h : s < t then updateY (u,continuumLandscapeSlab s t h g) else u

theorem measurable_yFlow (s t : ℝ) : Measurable (fun p : LandscapeField × YState =>
    yFlow p.1 p.2 s t) := by
  by_cases h : s < t
  · simp only [yFlow,dite_eq_left h]
    exact measurable_updateY.comp (measurable_snd.prodMk ((measurable_slab h).comp measurable_fst))
  simp only [yFlow,dite_eq_right h]
  exact measurable_snd

variable {g : LandscapeField} {s r t : ℝ}

theorem RegularLandscape.yFlow_apply (h : RegularLandscape g) (u : YState) (hst : s < t)
    (d y : ℝ) : (yFlow g u s t).val.val d y =
      evolve (landscapeValue g) (extendedPath (yProfile u d)) s t y -
      evolve (landscapeValue g) (extendedPath (yProfile u d)) s t 0 := by
  obtain ⟨_,hc⟩ := h.bound
  rw [yFlow,dite_eq_left hst]
  exact updateY_formula u hc (landscape_slice_continuous _ _) h.ordered hst
    (landscapeValue_eq g hst) d y

theorem RegularLandscape.exits (h : RegularLandscape g) (u : YState) (hst : s < t) (d : ℝ) :
    HasExits (landscapeValue g) (extendedPath (yProfile u d)) s t := by
  obtain ⟨_,hc⟩ := h.bound
  exact fun y => (hc.evolve_continuous (u.property.2 d).admissible
    (landscape_slice_continuous _ _)).2 t y hst

/-- Centering at the intermediate time cancels after the final recentering. -/
theorem RegularLandscape.flow (h : RegularLandscape g) (u : YState)
    (hsr : s ≤ r) (hrt : r ≤ t) : yFlow g (yFlow g u s r) r t = yFlow g u s t := by
  rcases hsr.eq_or_lt with rfl|hsr
  · simp [yFlow]
  rcases hrt.eq_or_lt with rfl|hrt
  · simp [yFlow]
  apply Subtype.ext
  apply Subtype.ext
  funext d
  ext x
  have he := evolve_composition h.metric hsr hrt (h.exits u hsr d)
    (h.exits u (hsr.trans hrt) d) (h.exits (yFlow g u s r) hrt d)
    (c := evolve (landscapeValue g) (extendedPath (yProfile u d)) s r 0)
    (fun z => congrArg Real.toEReal (h.yFlow_apply u hsr d z))
  rw [h.yFlow_apply _ hrt,h.yFlow_apply _ (hsr.trans hrt),he x,he 0,sub_sub_sub_cancel_right]

end
end StationaryHorizon
