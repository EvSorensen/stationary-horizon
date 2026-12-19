import Mathlib.Tactic

namespace StationaryHorizon

/-- Splitting the energy of a straight segment into its center-of-mass
term and the cost of the detour, with positive elapsed times. -/
theorem two_leg_energy {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    (a+b)^2/(u+v) ≤ a^2/u + b^2/v := by
  field_simp
  nlinarith only [sq_nonneg (a*v-b*u)]

/-- For endpoints in a window of radius 1/4, an excursion to radius
3/8 incurs a strict loss even after extending the time interval by 1/8. -/
theorem excursion_cost {x y z c d u v : ℝ}
    (hx : |x-c| ≤ 1/4) (hy : |y-c| ≤ 1/4) (hz : 3/8 ≤ |z-c|)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (ht : u+v = 9*d/8) :
    (x-y)^2/d + 1/(40*d) ≤ (x-z)^2/u + (z-y)^2/v := by
  have hxy : |x-y| ≤ 1/2 := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have h₁ : (x-y)^2 ≤ 1/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (x-y)) hxy 2
    rw [sq_abs] at hh
    linarith
  have h₂ : 1/64 ≤ (x-z)*(y-z) := by
    rw [abs_le] at hx hy
    rcases le_abs.mp hz with hl|hr
    · have ha : 1/8 ≤ z-x := by linarith
      have hb : 1/8 ≤ z-y := by linarith
      nlinarith only [mul_le_mul ha hb (by norm_num) (by linarith : 0 ≤ z-x)]
    · have ha : 1/8 ≤ x-z := by linarith
      have hb : 1/8 ≤ y-z := by linarith
      nlinarith only [mul_le_mul ha hb (by norm_num) (by linarith : 0 ≤ x-z)]
  rw [show (z-y)^2 = (y-z)^2 by ring]
  refine le_trans ?_ (two_leg_energy hu hv (x-z) (y-z))
  rw [ht]
  field_simp
  nlinarith only [h₁,h₂]

end StationaryHorizon
