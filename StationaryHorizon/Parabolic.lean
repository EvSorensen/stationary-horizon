module

public import StationaryHorizon.Crossing

@[expose] public section

open Filter
open scoped Topology

namespace StationaryHorizon

/-- Compare the field at two endpoints along starting points s * m.
Use s = 1 and x < y on the right, s = -1 and y < x on the left.
An error sublinear in m at each endpoint suffices. -/
theorem parabolic_increment {s x y t : ℝ} (ht : 0 < t) (hd : 0 < s * (y - x))
    {L : ℕ → ℝ → ℝ}
    (hx : Tendsto (fun m : ℕ => (L m x + (x - s * m)^2 / t) / m) atTop (𝓝 0))
    (hy : Tendsto (fun m : ℕ => (L m y + (y - s * m)^2 / t) / m) atTop (𝓝 0)) :
    Tendsto (fun m => L m y - L m x) atTop atTop := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((hy.sub hx).add (hm.const_div_atTop ((x^2 - y^2) / t))).add_const
    (2 * (s * (y - x)) / t)
  simp only [sub_zero, add_zero, zero_add] at h
  have hp : 0 < 2 * (s * (y - x)) / t := div_pos (mul_pos two_pos hd) ht
  apply (h.pos_mul_atTop hp hm).congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with m hpos
  field_simp
  ring

end StationaryHorizon
