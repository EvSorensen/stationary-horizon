import StationaryHorizon.RayLimit

open Filter Set

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d a : ℝ} {f : C(ℝ, ℝ)} {p : ℝ → EReal}

/-- Exact attraction on the time-zero line. Under simultaneous reversal
of space and time the slope parameter changes sign. -/
theorem IsRayLimit.attraction (h : IsRayLimit g d f)
    (hr : RegularLandscape (flipField g)) (hp : IsUC p) (hb : Basin p (-d))
    (ha : 0 < a) :
    let L := landscapeValue (flipField g)
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-a) a,
      evolve L p (-T) 0 x - evolve L p (-T) 0 0 = f (-x) := by
  intro L
  obtain ⟨ε,he,ht⟩ := h a ha
  obtain ⟨C,hC⟩ := hr.bound
  filter_upwards [ht,eventually_gt_atTop 0,
    tendsto_neg_atTop_atBot.eventually (hC.backward_exit hp hb ha he 0)] with T hu hT hex
  intro x hx
  have hs := neg_lt_zero.mpr hT
  have hh (z : ℝ) (hz : z ∈ ExitWindow L p a (-T) 0) :
      L z (-T) x 0 - L z (-T) 0 0 = f (-x) := by
    obtain ⟨hl,hr⟩ := hex hz
    have hv : |-z/T-d| ≤ ε := by
      apply abs_le.mpr
      constructor
      · rw [le_sub_iff_add_le,le_div_iff₀ hT]
        linarith only [hr]
      · rw [sub_le_iff_le_add,div_le_iff₀ hT]
        linarith only [hl]
    have he' := hu _ hv (show -x ∈ Icc (-a) a from
      ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)
    change landscapeValue g (-x) 0 (T*(-z/T)) T - landscapeValue g 0 0 (T*(-z/T)) T = _ at he'
    rw [mul_div_cancel₀ _ hT.ne'] at he'
    simpa only [L,flip_value g hs,neg_zero,neg_neg] using he'
  have ex : HasExits L p (-T) 0 :=
    fun y => (hC.evolve_continuous hp (landscape_slice_continuous _ _)).2 _ y hs
  obtain ⟨z,hz⟩ := ex x
  obtain ⟨w,hw⟩ := ex 0
  obtain ⟨u,hu,h₁,h₂⟩ := value_at_exit hz
  obtain ⟨v,hv,h₃,h₄⟩ := value_at_exit hw
  have hz' := hh z ⟨x,abs_le.mpr hx,hz⟩
  have hw' := hh w ⟨0,by simpa using ha.le,hw⟩
  unfold evolve
  linarith only [h₁,h₃,h₂ w v hv.ge,h₄ z u hu.ge,hz',hw']

end
end StationaryHorizon
