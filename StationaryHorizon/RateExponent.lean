import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

open Real

namespace StationaryHorizon

theorem rate_product_bound {a z u : ℝ} (ha : 0 < a) (haz : a < z) (hz : z < 1)
    (hu : u = (a+z)/2) (n m : ℕ) :
    (u/a)^m * ((1-a)/(1-u))^n * ((u/z)^m * ((1-z)/(1-u))^n) ≤
      exp (m * ((z-a)^2/(4*(a*z))) + n * (-((z-a)^2)/(4*(1-u)^2))) := by
  have hu₀ : 0 < u := by linarith
  have hu₁ : u < 1 := by linarith
  have hz₀ : 0 < z := by linarith
  have ha₁ : a < 1 := by linarith
  have h₁ : u/a * (u/z) = (z-a)^2/(4*(a*z)) + 1 := by
    field_simp
    rw [hu]
    ring
  have h₂ : (1-a)/(1-u) * ((1-z)/(1-u)) = -((z-a)^2)/(4*(1-u)^2) + 1 := by
    have h : 0 < 1-u := by linarith
    field_simp
    rw [hu]
    ring
  rw [mul_mul_mul_comm,← mul_pow,← mul_pow,exp_add,exp_nat_mul,exp_nat_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (h₁.le.trans (add_one_le_exp _)) _
  · exact pow_le_pow_left₀ (by positivity) (h₂.le.trans (add_one_le_exp _)) _

theorem rate_exponent_bound {a z u : ℝ} (ha : 0 < a) (haz : a < z) (hz : z < 1)
    (hu : u = (a+z)/2) {n m : ℕ} (hc : (m:ℝ)*(1-a)^2 ≤ n*a^2) :
    m * ((z-a)^2/(4*(a*z))) + n * (-((z-a)^2)/(4*(1-u)^2)) ≤
      -((m:ℝ)*(z-a)^3/4) := by
  have hz₀ := ha.trans haz
  have ha₁ := haz.trans hz
  have hu₁ : u < 1 := by linarith
  have hna : (m:ℝ)*(1-u)^2 ≤ n*a^2 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (show 1-u ≤ 1-a by linarith) 2) (Nat.cast_nonneg m)) hc
  have hdiv : (m:ℝ)/a^2 ≤ n/(1-u)^2 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr hna
  have hrat : 1/(a*z) - 1/a^2 ≤ -(z-a) := by
    have hp : a^2*z ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg _) hz.le).trans (by nlinarith)
    rw [show 1/(a*z) - 1/a^2 = -(z-a)/(a^2*z) by field_simp; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr haz.le) (sub_nonneg.mpr hp)]
  have hd := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (z-a))
  have hr := mul_le_mul_of_nonneg_right hrat (show 0 ≤ (m:ℝ)*(z-a)^2 by positivity)
  simp only [div_eq_mul_inv,mul_inv_rev] at hd hr ⊢
  linarith only [hd,hr]

end StationaryHorizon
