import StationaryHorizon.QuadCubic
import StationaryHorizon.RateDisplacement

open MeasureTheory Real

namespace StationaryHorizon

/-- An endpoint formulation of the corrected C.4 estimate. The
quantity in the last hypothesis measures signed displacement from
the characteristic direction without dividing by a lattice index. -/
theorem horizontal_cubic {z c b r : ℝ} {n m : ℕ}
    (hz : 0 < z) (hz' : z < 1) (hc : 0 < c) (hb : 0 < b) (hr : 0 < r)
    (hm : c*r^3 ≤ m) (ht : (m:ℝ)+n ≤ 3*r^3)
    (hg : c*b*r^2 ≤ (n:ℝ)*z^2 - m*(1-z)^2) :
    (regionLaw z).real {p | quadExit p false n m} ≤ exp (-(c^4/1728)*b^3) := by
  obtain ⟨a,ha,haz,he,h⟩ := rate_displacement hz hz' hc hb hr ht hg
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_of_lt_of_le (by positivity) hm)
  apply (quad_horizontal_bound ha haz hz' (by omega) h).trans
  rw [he]
  exact exp_le_exp.mpr (cubic_exponent hc hb hr hm)

theorem vertical_cubic {z c b r : ℝ} {n m : ℕ}
    (hz : 0 < z) (hz' : z < 1) (hc : 0 < c) (hb : 0 < b) (hr : 0 < r)
    (hn : c*r^3 ≤ n) (ht : (m:ℝ)+n ≤ 3*r^3)
    (hg : c*b*r^2 ≤ (m:ℝ)*(1-z)^2 - n*z^2) :
    (regionLaw z).real {p | quadExit p true n m} ≤ exp (-(c^4/1728)*b^3) := by
  obtain ⟨a,ha,haz,he,h⟩ := rate_displacement (sub_pos.mpr hz') (by linarith) hc hb hr
    (show (n:ℝ)+m ≤ 3*r^3 by linarith) (by rw [sub_sub_cancel]; exact hg)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_of_lt_of_le (by positivity) hn)
  have hu : (n:ℝ)*(1-a)^2 ≤ m*(1-(1-a))^2 := by rwa [sub_sub_cancel]
  apply (quad_vertical_bound hz (by linarith) (by linarith) (by omega) hu).trans
  rw [show 1-a-z = c*b/(6*r) by linarith]
  exact exp_le_exp.mpr (cubic_exponent hc hb hr hn)

end StationaryHorizon
