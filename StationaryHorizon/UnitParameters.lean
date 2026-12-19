import StationaryHorizon.DOVClock

open Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- The continuum unit interval has k row transitions and k+1 rows.
Here the clock uses the transition count. -/
def transitionScale (k : ℕ) := (k:ℝ)^((1:ℝ)/6)

def unitParameters (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let a := transitionScale k
  let r := sheetScale k
  (a/r,(r/a)^2,2*a*(r^3-a^3),1/a^2)

theorem transitionScale_cube (k : ℕ) : (transitionScale k)^3 = Real.sqrt (k:ℝ) := by
  unfold transitionScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), Real.sqrt_eq_rpow]
  norm_num

theorem transitionScale_clock (k : ℕ) (x : ℝ) :
    start (transitionScale k) x = 2*x*(k:ℝ)^(-(1:ℝ)/3) := by
  unfold start transitionScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), neg_div, Real.rpow_neg (Nat.cast_nonneg k)]
  norm_num
  ring

theorem transitionScale_tendsto : Tendsto transitionScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop

private theorem small_center :
    Tendsto (fun k => 2*transitionScale k*((sheetScale k)^3-(transitionScale k)^3))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun k => 2/(transitionScale k)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simp only [sq]; exact transitionScale_tendsto.atTop_mul_atTop₀ transitionScale_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with k
    rw [sheetScale_cube, transitionScale_cube]
    exact mul_nonneg (by unfold transitionScale; positivity)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
  · filter_upwards [eventually_gt_atTop 0] with k hk
    let a := transitionScale k
    let r := sheetScale k
    have ha : 0 < a := by unfold a transitionScale; positivity
    have hr : 0 < r := by unfold r sheetScale; positivity
    have he : (r^3-a^3)*(r^3+a^3) = 1 := by
      unfold r a
      rw [sheetScale_cube, transitionScale_cube, mul_comm, ← sq_sub_sq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have h : r^3-a^3 = 1/(r^3+a^3) := (eq_div_iff (by positivity)).mpr he
    change 2*a*(r^3-a^3) ≤ 2/a^2
    rw [h]
    field_simp
    nlinarith [show 0 < r^3 by positivity]

theorem unitParameters_tendsto : Tendsto unitParameters atTop (𝓝 (1,1,0,0)) := by
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)/k) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply]
    field_simp
  have hr : Tendsto (fun k => sheetScale k / transitionScale k) atTop (𝓝 1) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/6)).continuousAt.tendsto.comp ht
    rw [Real.one_rpow] at h
    apply h.congr'
    filter_upwards with k
    simp only [Function.comp_apply, Real.div_rpow (by positivity : 0 ≤ (k:ℝ)+1) (Nat.cast_nonneg k)]
    rfl
  have ha : Tendsto (fun k => transitionScale k / sheetScale k) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hr.inv₀ one_ne_zero
  have hu : Tendsto (fun k => 1/(transitionScale k)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simp only [sq]; exact transitionScale_tendsto.atTop_mul_atTop₀ transitionScale_tendsto)
  have hh : Tendsto (fun k => (sheetScale k / transitionScale k)^2) atTop (𝓝 1) := by
    simpa using hr.pow 2
  exact ha.prodMk_nhds (hh.prodMk_nhds (small_center.prodMk_nhds hu))

end
end StationaryHorizon
