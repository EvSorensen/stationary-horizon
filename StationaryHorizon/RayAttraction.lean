import StationaryHorizon.RayLimit

open Filter Set

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d a : ℝ} {f : C(ℝ, ℝ)} {p : ℝ → EReal}

def IsLineLimit (L : ℝ → ℝ → ℝ → ℝ → ℝ) (s d : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, |v-d| ≤ ε →
    ∀ x ∈ Icc (-a) a, L x s (u*v) u - L 0 s (u*v) u = f x

/-- Exact attraction on the line at time s. Under simultaneous reversal
of space and time the slope parameter changes sign. -/
theorem IsLineLimit.attraction {s : ℝ} {F : ℝ → ℝ}
    (h : IsLineLimit (landscapeValue g) s d F)
    (hr : RegularLandscape (flipField g)) (hp : IsUC p) (hb : Basin p (-d))
    (ha : 0 < a) :
    let L := landscapeValue (flipField g)
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-a) a,
      evolve L p (-T) (-s) x - evolve L p (-T) (-s) 0 = F (-x) := by
  intro L
  obtain ⟨ε,he,ht⟩ := h a ha
  obtain ⟨C,hC⟩ := hr.bound
  filter_upwards [ht,eventually_gt_atTop 0,eventually_gt_atTop s,
    tendsto_neg_atTop_atBot.eventually (hC.backward_exit hp hb ha he (-s))] with T hu hT hTs hex
  intro x hx
  have hs := neg_lt_neg hTs
  have hh (z : ℝ) (hz : z ∈ ExitWindow L p a (-T) (-s)) :
      L z (-T) x (-s) - L z (-T) 0 (-s) = F (-x) := by
    obtain ⟨hl,hr⟩ := hex hz
    have hv : |-z/T-d| ≤ ε := by
      apply abs_le.mpr
      constructor
      · rw [le_sub_iff_add_le,le_div_iff₀ hT]
        linarith only [hr]
      · rw [sub_le_iff_le_add,div_le_iff₀ hT]
        linarith only [hl]
    have he' := hu _ hv _ (show -x ∈ Icc (-a) a from
      ⟨neg_le_neg hx.2,by linarith [hx.1]⟩)
    change landscapeValue g (-x) s (T*(-z/T)) T - landscapeValue g 0 s (T*(-z/T)) T = _ at he'
    rw [mul_div_cancel₀ _ hT.ne'] at he'
    simpa only [L,flip_value g hs,neg_zero,neg_neg] using he'
  have ex : HasExits L p (-T) (-s) :=
    fun y => (hC.evolve_continuous hp (landscape_slice_continuous _ _)).2 _ y hs
  obtain ⟨z,hz⟩ := ex x
  obtain ⟨w,hw⟩ := ex 0
  obtain ⟨u,hu,h₁,h₂⟩ := value_at_exit hz
  obtain ⟨v,hv,h₃,h₄⟩ := value_at_exit hw
  have hz' := hh z ⟨x,abs_le.mpr hx,hz⟩
  have hw' := hh w ⟨0,by simpa using ha.le,hw⟩
  unfold evolve
  linarith only [h₁,h₃,h₂ w v hv.ge,h₄ z u hu.ge,hz',hw']

/-- Exact attraction on the time-zero line. Under simultaneous reversal
of space and time the slope parameter changes sign. -/
theorem IsRayLimit.attraction (h : IsRayLimit g d f)
    (hr : RegularLandscape (flipField g)) (hp : IsUC p) (hb : Basin p (-d))
    (ha : 0 < a) :
    let L := landscapeValue (flipField g)
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-a) a,
      evolve L p (-T) 0 x - evolve L p (-T) 0 0 = f (-x) := by
  have h' : IsLineLimit (landscapeValue g) 0 d f := by
    intro a ha
    obtain ⟨ε,he,hu⟩ := h a ha
    refine ⟨ε,he,?_⟩
    filter_upwards [hu] with u hw
    exact fun v hv _ hx => hw v hv hx
  simpa only [neg_zero] using h'.attraction hr hp hb ha

end
end StationaryHorizon
