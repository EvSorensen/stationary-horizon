module

public import StationaryHorizon.ScaledBLPP
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter

namespace StationaryHorizon

noncomputable section

/-- DOV indices start at zero, so k denotes k + 1 Brownian rows. -/
def sheetScale (k : ℕ) := ((k : ℝ) + 1) ^ (1/6 : ℝ)

theorem sheetScale_tendsto : Tendsto sheetScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem sheetScale_cube (k : ℕ) : (sheetScale k)^3 = Real.sqrt ((k : ℝ)+1) := by
  unfold sheetScale
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k : ℝ)+1), Real.sqrt_eq_rpow]
  norm_num

theorem start_sheetScale (k : ℕ) (x : ℝ) :
    start (sheetScale k) x = 2*x*((k : ℝ)+1)^(-(1/3 : ℝ)) := by
  unfold start sheetScale
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k : ℝ)+1),
    Real.rpow_neg (by positivity : 0 ≤ (k : ℝ)+1)]
  norm_num
  ring

theorem endpoint_sheetScale (k : ℕ) (y : ℝ) :
    endpoint (sheetScale k) y = 1 + 2*y*((k : ℝ)+1)^(-(1/3 : ℝ)) := by
  rw [endpoint, start_sheetScale, add_comm]

end
end StationaryHorizon
