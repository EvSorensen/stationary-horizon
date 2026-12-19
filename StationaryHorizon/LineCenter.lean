import Mathlib.Tactic

namespace StationaryHorizon

theorem line_center_error {x z t r C y R d : ℝ} (ht : 0 < t) (hr : 1 ≤ r)
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hz' : z < 1)
    (hc : |z-x| *r ≤ C) (hy : |y| ≤ R)
    (hd : d ≤ t*r^3*x^2+y*r^2) (hd' : t*r^3*x^2+y*r^2 < d+1) :
    |d-t*r^3*z^2| ≤ (2*t*C+R+1)*r^2 := by
  have hr' : 0 < r := by linarith
  have he : |z^2-x^2| *r ≤ 2*C := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hz hx)]
    nlinarith only [hc,mul_nonneg (show 0 ≤ 2-(z+x) by linarith)
      (mul_nonneg (abs_nonneg (z-x)) hr'.le)]
  have hu : |t*r^3*z^2-t*r^3*x^2| ≤ 2*t*C*r^2 := by
    rw [← mul_sub,abs_mul,abs_of_pos (show 0 < t*r^3 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ t*r^2 by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hy).1 (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hy).2 (sq_nonneg r)
  have h₃ : 1 ≤ r^2 := by nlinarith
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hd,hd',h₁,h₂,h₃,hu.1,hu.2]

theorem line_rate_range {x z r C : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hc : |z-x| *r ≤ C) (hs : 2*C ≤ x*r) :
    0 < z ∧ x^2/4 ≤ z^2 := by
  have h := mul_le_mul_of_nonneg_right (neg_le_abs (z-x)) hr.le
  have hz : x/2 ≤ z := le_of_mul_le_mul_right (by linarith only [h,hc,hs]) hr
  exact ⟨by linarith,by nlinarith⟩

end StationaryHorizon
