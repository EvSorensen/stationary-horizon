import Mathlib.Tactic

namespace StationaryHorizon

/-- Move the rate a short distance toward the characteristic. A bound
on the derivative of n*z² - m*(1-z)² keeps its sign positive. -/
theorem rate_displacement {z c b r : ℝ} {n m : ℕ}
    (hz : 0 < z) (hz' : z < 1) (hc : 0 < c) (hb : 0 < b) (hr : 0 < r)
    (ht : (m:ℝ)+n ≤ 3*r^3)
    (hg : c*b*r^2 ≤ (n:ℝ)*z^2 - m*(1-z)^2) :
    ∃ a, 0 < a ∧ a < z ∧ z-a = c*b/(6*r) ∧ (m:ℝ)*(1-a)^2 ≤ n*a^2 := by
  let d := c*b/(6*r)
  have hd : 0 < d := by unfold d; positivity
  have he : 2*(3*r^3)*d = c*b*r^2 := by unfold d; field_simp; ring
  have hz₂ : z^2 ≤ z := by nlinarith
  have hng : (n:ℝ)*z^2 - m*(1-z)^2 ≤ 3*r^3*z := by
    have hn := mul_le_mul_of_nonneg_left hz₂ (Nat.cast_nonneg n)
    have hu := mul_le_mul_of_nonneg_right ht hz.le
    nlinarith only [hn,hu,mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (1-z)),
      mul_nonneg (Nat.cast_nonneg m) hz.le]
  have hdz : d < z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*r^3 by positivity)
    linarith only [he,hg,hng,show 0 < c*b*r^2 by positivity]
  refine ⟨z-d,by linarith,by linarith,by ring,?_⟩
  have hi : z^2-(z-d)^2 ≤ 2*d := by nlinarith
  have hj : (1-(z-d))^2-(1-z)^2 ≤ 2*d := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg m)
  have h₃ := mul_le_mul_of_nonneg_right ht hd.le
  linarith only [h₁,h₂,h₃,he,hg]

theorem cubic_exponent {c b r : ℝ} {m : ℕ}
    (hc : 0 < c) (hb : 0 < b) (hr : 0 < r) (hm : c*r^3 ≤ m) :
    -(m:ℝ)*(c*b/(6*r))^3/8 ≤ -(c^4/1728)*b^3 := by
  have he : -(c*r^3)*(c*b/(6*r))^3/8 = -(c^4/1728)*b^3 := by
    field_simp
    ring
  rw [← he]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hm) (by positivity)) (by norm_num)

end StationaryHorizon
