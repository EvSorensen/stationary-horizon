import StationaryHorizon.Move

open MeasureTheory ProbabilityTheory PathLaws.DL Set

namespace StationaryHorizon

noncomputable section

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

variable {q : ℝ}

def dilatePoint (hq : 0 < q) : C(LandscapeDomain, LandscapeDomain) :=
  ⟨fun p => continuumMetricPoint (p.val 0/q^2) (p.val 1/q^2)
    (p.val 2/q^3) (p.val 3/q^3) (div_lt_div_of_pos_right p.property (by positivity)), by
    have hc (i : Fin 4) : Continuous (fun p : LandscapeDomain => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> exact (hc _).div_const _⟩

def dilateLandscape (hq : 0 < q) (g : LandscapeField) : LandscapeField :=
  q • g.comp (dilatePoint hq)

theorem measurable_dilateLandscape (hq : 0 < q) : Measurable (dilateLandscape hq) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    measurable_const.mul (ContinuousMap.measurable_eval (dilatePoint hq p))

theorem dilate_value (hq : 0 < q) (g : LandscapeField) {s t : ℝ} (h : s < t) (x y : ℝ) :
    landscapeValue (dilateLandscape hq g) x s y t =
      q * landscapeValue g (x/q^2) (s/q^3) (y/q^2) (t/q^3) := by
  rw [landscapeValue_eq _ h,landscapeValue_eq _
    (div_lt_div_of_pos_right h (show 0 < q^3 by positivity))]
  rfl

theorem dilate_inverse (hq : 0 < q) (g : LandscapeField) :
    dilateLandscape (inv_pos.mpr hq) (dilateLandscape hq g) = g := by
  apply field_ext
  intro x s y t hst
  rw [dilate_value _ _ hst,dilate_value _ _ (div_lt_div_of_pos_right hst
    (show 0 < q⁻¹^3 by positivity))]
  simp only [inv_pow,div_inv_eq_mul,mul_div_cancel_right₀ _ (pow_ne_zero _ hq.ne'),
    inv_mul_cancel_left₀ hq.ne']

def dilateField (hq : 0 < q) : LandscapeField ≃ᵐ LandscapeField where
  toFun := dilateLandscape hq
  invFun := dilateLandscape (inv_pos.mpr hq)
  left_inv := dilate_inverse hq
  right_inv g := by simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hq) g
  measurable_toFun := measurable_dilateLandscape _
  measurable_invFun := measurable_dilateLandscape _

theorem dilate_metric (hq : 0 < q) (g : LandscapeField) (h : MetricComposition (landscapeValue g)) :
    MetricComposition (landscapeValue (dilateLandscape hq g)) := by
  intro x y s r t hsr hrt
  simp_rw [dilate_value hq g hsr,dilate_value hq g hrt,dilate_value hq g (hsr.trans hrt)]
  obtain ⟨⟨z,hz⟩,hu⟩ := h (x/q^2) (y/q^2) (s/q^3) (r/q^3) (t/q^3)
    (div_lt_div_of_pos_right hsr (by positivity)) (div_lt_div_of_pos_right hrt (by positivity))
  constructor
  · refine ⟨z*q^2,?_⟩
    dsimp only at hz ⊢
    rw [mul_div_cancel_right₀ _ (by positivity),← mul_add, hz]
  · rintro _ ⟨w,rfl⟩
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hu (mem_range_self (w/q^2))) hq.le

end
end StationaryHorizon
