import StationaryHorizon.SignedEvolution
import StationaryHorizon.Sublinear

open Filter Set

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s t : ℝ} {g : LandscapeField}

/-- At fixed times the parabolic term wins over both errors when we
move the target by one time increment toward a receding start. -/
theorem GlobalParabolicBound.far_gain (h : GlobalParabolicBound L C)
    (hst : s < t) (z B : ℝ) :
    (∀ᶠ x in atTop, B < L x s (z+(t-s)) t - L x s z t) ∧
    (∀ᶠ x in atBot, B < L x s (z-(t-s)) t - L x s z t) := by
  have hd := sub_pos.mpr hst
  obtain ⟨A,_,ha⟩ := h.sublinear (s := s) hd hd (show (0:ℝ) < 1/2 by norm_num)
  have ht (x y) := abs_le.mp (ha x y t le_rfl le_rfl)
  constructor
  · filter_upwards [eventually_ge_atTop (0:ℝ),
      eventually_gt_atTop (B + 2*A + 2*z + (t-s) + (|z|+|z+(t-s)|)/2)] with x hx hb
    have he : (x-z)^2/(t-s) - (x-(z+(t-s)))^2/(t-s) = 2*(x-z)-(t-s) := by
      field_simp
      ring
    have hl := (ht x (z+(t-s))).1
    have hu := (ht x z).2
    rw [abs_of_nonneg hx] at hl hu
    linarith only [hl,hu,he,hb]
  · filter_upwards [eventually_le_atBot (0:ℝ),
      eventually_lt_atBot (-(B + 2*A - 2*z + (t-s) + (|z|+|z-(t-s)|)/2))] with x hx hb
    have he : (x-z)^2/(t-s) - (x-(z-(t-s)))^2/(t-s) = -2*(x-z)-(t-s) := by
      field_simp
      ring
    have hl := (ht x (z-(t-s))).1
    have hu := (ht x z).2
    rw [abs_of_nonpos hx] at hl hu
    linarith only [hl,hu,he,hb]

/-- Every maximizing endpoint tends to the corresponding infinity.
Quadrangle comparison against the origin avoids any growth hypothesis
on the terminal data. -/
theorem RegularLandscape.escape (h : RegularLandscape g) (hst : s < t)
    (f : ℝ → ℝ) (U : ℝ) (hu : ∀ z, landscapeValue g 0 s z t + f z ≤ U) (a : ℝ) :
    (∀ᶠ x in atTop, ∀ z, (∀ y, landscapeValue g x s y t + f y ≤
      landscapeValue g x s z t + f z) → a < z) ∧
    (∀ᶠ x in atBot, ∀ z, (∀ y, landscapeValue g x s y t + f y ≤
      landscapeValue g x s z t + f z) → z < a) := by
  obtain ⟨C,hc⟩ := h.bound
  have ht (y : ℝ) := hc.far_gain hst a (U - landscapeValue g 0 s a t - f y)
  constructor
  · filter_upwards [(ht (a+(t-s))).1,eventually_ge_atTop (0:ℝ)] with x hx hx'
    intro z hz
    by_contra! hza
    linarith only [hx,h.ordered s t hst 0 x z a hx' hza,hu z,hz (a+(t-s))]
  · filter_upwards [(ht (a-(t-s))).2,eventually_le_atBot (0:ℝ)] with x hx hx'
    intro z hz
    by_contra! hza
    linarith only [hx,h.ordered s t hst x 0 a z hx' hza,hu z,hz (a-(t-s))]

end StationaryHorizon
