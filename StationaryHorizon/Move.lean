import StationaryHorizon.Flip

open MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft Set

namespace StationaryHorizon

noncomputable section

local instance : LocallyCompactSpace LandscapeDomain :=
  (isOpen_lt (continuous_apply (2 : Fin 4))
    (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

theorem field_ext {f g : LandscapeField}
    (h : ∀ x s y t, s < t → landscapeValue f x s y t = landscapeValue g x s y t) :
    f = g := by
  ext p
  have he := h (p.val 0) (p.val 2) (p.val 1) (p.val 3) p.property
  simp only [landscapeValue,dite_eq_left p.property] at he
  have hp : continuumMetricPoint (p.val 0) (p.val 1) (p.val 2) (p.val 3) p.property = p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rwa [hp] at he

def movePoint (a b c : ℝ) : C(LandscapeDomain, LandscapeDomain) :=
  ⟨fun p => continuumMetricPoint (p.val 0 + (a+c*p.val 2)) (p.val 1 + (a+c*p.val 3))
    (p.val 2 + b) (p.val 3 + b) (add_lt_add_left p.property b), by
    have hc (i : Fin 4) : Continuous (fun p : LandscapeDomain => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact (hc 0).add (continuous_const.add (continuous_const.mul (hc 2)))
    · exact (hc 1).add (continuous_const.add (continuous_const.mul (hc 3)))
    · exact (hc 2).add continuous_const
    · exact (hc 3).add continuous_const⟩

def moveLandscape (a b c : ℝ) (g : LandscapeField) : LandscapeField :=
  ⟨fun p => g (movePoint a b c p) + (2*c*(p.val 1-p.val 0)+c^2*(p.val 3-p.val 2)), by
    have hc (i : Fin 4) : Continuous (fun p : LandscapeDomain => p.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (g.continuous.comp (movePoint a b c).continuous).add
      ((continuous_const.mul ((hc 1).sub (hc 0))).add (continuous_const.mul ((hc 3).sub (hc 2))))⟩

theorem measurable_moveLandscape (a b c : ℝ) : Measurable (moveLandscape a b c) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    (ContinuousMap.measurable_eval (movePoint a b c p)).add_const _

theorem move_value (a b c : ℝ) (g : LandscapeField) {s t : ℝ} (h : s < t) (x y : ℝ) :
    landscapeValue (moveLandscape a b c g) x s y t =
      landscapeValue g (x+(a+c*s)) (s+b) (y+(a+c*t)) (t+b) +
        (2*c*(y-x)+c^2*(t-s)) := by
  rw [landscapeValue_eq _ h,landscapeValue_eq _ (add_lt_add_left h b)]
  rfl

theorem move_inverse (a b c : ℝ) (g : LandscapeField) :
    moveLandscape (c*b-a) (-b) (-c) (moveLandscape a b c g) = g := by
  apply field_ext
  intro x s y t hst
  rw [move_value _ _ _ _ hst,move_value _ _ _ _ (add_lt_add_left hst (-b))]
  ring_nf

def moveField (a b c : ℝ) : LandscapeField ≃ᵐ LandscapeField where
  toFun := moveLandscape a b c
  invFun := moveLandscape (c*b-a) (-b) (-c)
  left_inv := move_inverse a b c
  right_inv g := by
    have h := move_inverse (c*b-a) (-b) (-c) g
    rwa [show -c * -b - (c*b-a) = a by ring,neg_neg,neg_neg] at h
  measurable_toFun := measurable_moveLandscape _ _ _
  measurable_invFun := measurable_moveLandscape _ _ _

theorem move_metric (a b c : ℝ) (g : LandscapeField) (h : MetricComposition (landscapeValue g)) :
    MetricComposition (landscapeValue (moveLandscape a b c g)) := by
  intro x y s r t hsr hrt
  simp_rw [move_value a b c g hsr,move_value a b c g hrt,move_value a b c g (hsr.trans hrt)]
  obtain ⟨⟨z,hz⟩,hu⟩ := h (x+(a+c*s)) (y+(a+c*t)) (s+b) (r+b) (t+b)
    (add_lt_add_left hsr b) (add_lt_add_left hrt b)
  constructor
  · refine ⟨z-(a+c*r),?_⟩
    dsimp only at hz ⊢
    rw [sub_add_cancel,← hz]
    ring
  · rintro _ ⟨w,rfl⟩
    have hw := hu (mem_range_self (w+(a+c*r)))
    dsimp only at hw ⊢
    linarith only [hw]

end
end StationaryHorizon
