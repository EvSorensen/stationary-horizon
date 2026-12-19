import StationaryHorizon.LandscapeNoise

open Real Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C M T : ℝ}

/-- A bound for one landscape value in a box growing at speed M.
The excess speed w is left free, to allow arbitrary intermediate points. -/
theorem GlobalParabolicBound.box_noise (h : GlobalParabolicBound L C)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (x s y t w : ℝ)
    (hd : 1 ≤ t-s) (hu : t-s ≤ 4*T)
    (hb : |x|+|y|+|s|+|t| ≤ 20*M*T*(1+|w|)) :
    |L x s y t + (x-y)^2/(t-s)| ≤ 3072*C*M*T^(5/6:ℝ)*(1+|w|) := by
  have hm : 0 < M := by linarith
  have ht : 0 < T := by linarith
  have hc := h.1
  have h₁ : (t-s)^(1/3:ℝ) ≤ 4*T^(1/3:ℝ) := by
    refine (rpow_le_rpow (by linarith : 0 ≤ t-s) hu (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  have h₂ : √(2*(2+exitRadius y s t x)) ≤ 48*M*(1+|w|)*√T := by
    have hv : 1 ≤ M*T*(1+|w|) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hT)
        (by linarith [abs_nonneg w])
    have hA : 1 ≤ 48*M*(1+|w|) := by nlinarith [mul_nonneg hm.le (abs_nonneg w)]
    have he : 2*(2+exitRadius y s t x) ≤ 48*M*(1+|w|)*T := by
      linarith only [exitRadius_le y s t x,hb,hv]
    apply (sqrt_le_sqrt he).trans
    rw [sqrt_mul (by linarith only [hA])]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (Or.inr hA)) (sqrt_nonneg _)
  refine (h.sqrt_error x s y t hd).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 16*C))
    h₂ (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [sqrt_eq_rpow, show (5/6:ℝ) = 1/3+1/2 by norm_num, rpow_add ht]
  ring

theorem cone_box (hM : 1 ≤ M) (hT : 1 ≤ T) (u x s v w : ℝ)
    (hx : |x| ≤ M) (hs : |s| ≤ M) (hv : |v| ≤ M) (hu : 2*T ≤ u) (hu' : u ≤ 4*T) :
    let B := 5*M*T*(1+|w|)
    |x| ≤ B ∧ |s| ≤ B ∧ |x+u*v| ≤ B ∧ |s+u| ≤ B ∧
    |x+T*(v+w)| ≤ B ∧ |s+T| ≤ B := by
  have ht : 0 < T := by linarith
  have h₁ : M ≤ M*T := by nlinarith
  have h₂ : T ≤ M*T := by nlinarith
  have h₃ : T*|w| ≤ M*T*|w| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg w)
  have h₄ : 0 ≤ T*|w| := by positivity
  have h₅ : |u*v| ≤ 4*T*M := by
    rw [abs_mul,abs_of_pos (show 0 < u by linarith)]
    exact mul_le_mul hu' hv (abs_nonneg _) (by positivity)
  have h₆ : |T*(v+w)| ≤ T*(M+|w|) := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by gcongr)) ht.le
  have h₇ := abs_add_le s u
  have h₈ := abs_add_le s T
  rw [abs_of_pos (show 0 < u by linarith)] at h₇
  rw [abs_of_pos ht] at h₈
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [abs_add_le x (u*v),abs_add_le x (T*(v+w))]

end
end StationaryHorizon
