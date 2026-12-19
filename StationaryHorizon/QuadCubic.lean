import StationaryHorizon.ExitRate
import StationaryHorizon.RateExponent

open MeasureTheory ProbabilityTheory Real

namespace StationaryHorizon

theorem rate_product_cubic {a z u : ℝ} (ha : 0 < a) (haz : a < z) (hz : z < 1)
    (hu : u = (a+z)/2) {n m : ℕ} (hc : (m:ℝ)*(1-a)^2 ≤ n*a^2)
    {p : ℝ} (hb : p^2 ≤ rateMoment u a n m * rateMoment u z n m) :
    p ≤ exp (-(m:ℝ)*(z-a)^3/8) := by
  have hh := (hb.trans (rate_product_bound ha haz hz hu n m)).trans
    (exp_le_exp.mpr (rate_exponent_bound ha haz hz hu hc))
  have he : exp (-(m:ℝ)*(z-a)^3/8)^2 = exp (-((m:ℝ)*(z-a)^3/4)) := by
    rw [sq,← exp_add]
    congr 1
    ring
  rw [← he] at hh
  exact le_of_sq_le_sq hh (exp_pos _).le

theorem quad_horizontal_bound {z a : ℝ} {n m : ℕ} (ha : 0 < a) (haz : a < z)
    (hz : z < 1) (h : 0 < n+m) (hc : (m:ℝ)*(1-a)^2 ≤ n*a^2) :
    (regionLaw z).real {p | quadExit p false n m} ≤ exp (-(m:ℝ)*(z-a)^3/8) :=
  rate_product_cubic ha haz hz rfl hc (exit_horizontal_product ha haz hz h)

theorem quad_vertical_bound {z a : ℝ} {n m : ℕ} (hz : 0 < z) (hza : z < a)
    (ha : a < 1) (h : 0 < n+m) (hc : (n:ℝ)*a^2 ≤ m*(1-a)^2) :
    (regionLaw z).real {p | quadExit p true n m} ≤ exp (-(n:ℝ)*(a-z)^3/8) := by
  let u := (a+z)/2
  have h' : 1-a < 1-z := by linarith
  have he (b : ℝ) : rateMoment (1-u) (1-b) m n = rateMoment b u n m := by
    simp only [rateMoment,sub_sub_cancel]
    rw [mul_comm]
  rw [show a-z = (1-z)-(1-a) by ring]
  apply rate_product_cubic (sub_pos.mpr ha) h' (by linarith)
    (show 1-u = ((1-a)+(1-z))/2 by unfold u; ring) (n := m)
  · rwa [sub_sub_cancel]
  rw [he,he]
  exact exit_vertical_product hz hza ha h

end StationaryHorizon
