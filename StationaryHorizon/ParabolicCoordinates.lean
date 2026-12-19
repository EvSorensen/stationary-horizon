import StationaryHorizon.LandscapeSlab
import PathLaws.LastPassage.ContinuumLandscapeGlobalParabolicBound

open MeasureTheory PathLaws.DL Real

namespace StationaryHorizon

noncomputable section

/-- Express the upstream bound in space-time coordinates, retaining the
Euclidean norm and making the witness strictly positive. -/
theorem parabolic_coordinates {g : LandscapeField} {C : ℝ}
    (hn : 0 ≤ C)
    (hw : ∀ p : {p : Fin 4 → ℝ // p 2 < p 3},
      let d := p.val 3 - p.val 2
      let N := 2 + √(∑ j, (p.val j)^2)
      |g p + (p.val 0 - p.val 1)^2/d| ≤
        C * d^(1/3:ℝ) * log (2*N/d)^(4/3:ℝ) * log N^(2/3:ℝ)) :
    GlobalParabolicBound (landscapeValue g) (C+1) := by
  refine ⟨by positivity,?_⟩
  intro x s y t hst
  let p := continuumMetricPoint x y s t hst
  have hN : 2 + √(∑ j, (p.val j)^2) = 2 + exitRadius y s t x := by
    simp [p,continuumMetricPoint,Fin.sum_univ_four,exitRadius,add_comm,add_left_comm,add_assoc]
  have hd : 0 < p.val 3 - p.val 2 := sub_pos.mpr p.property
  have h₁ := (Real.log_nonneg (by norm_num : 1 ≤ √2)).trans
    (continuum_landscape_euclidean_log_lower_bound p.val p.property)
  have h₂ : 0 ≤ log (2 + √(∑ j, (p.val j)^2)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (∑ j, (p.val j)^2)])
  dsimp only
  rw [landscapeValue_eq g hst,← hN]
  refine (hw p).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hd.le _)) (Real.rpow_nonneg h₁ _)) (Real.rpow_nonneg h₂ _)

end
end StationaryHorizon
