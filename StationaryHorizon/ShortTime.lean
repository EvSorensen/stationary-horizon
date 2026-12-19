import StationaryHorizon.Sublinear

open Real

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

/-- After multiplication by the elapsed time, the parabolic error
is uniformly small near the diagonal on bounded sets. -/
theorem GlobalParabolicBound.short_time (h : GlobalParabolicBound L C) (a : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x s y t : ℝ, |x| ≤ a → |y| ≤ a → |s| ≤ a → |t| ≤ a →
      s < t → t-s ≤ δ → |L x s y t + (x-y)^2/(t-s)| ≤ η/(t-s) := by
  let A := 4+8*|a|
  let ε := η/(2*A)
  let B := (16*C)^2/(4*ε)
  have hc := h.1
  have hA : 0 < A := by unfold A; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hb : 0 < B := by unfold B; positivity
  have hea : ε*A = η/2 := by unfold ε; field_simp
  refine ⟨min 1 (η/(2*B)),by positivity,?_⟩
  intro x s y t hx hy hs ht hst hd
  let N := 2+exitRadius y s t x
  have hn : 2 ≤ N := le_add_of_nonneg_right (sqrt_nonneg _)
  have hN : 2*N ≤ A := by
    unfold N A
    linarith [exitRadius_le y s t x,le_abs_self a]
  have hp := sub_pos.mpr hst
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd
  have h₃ : t-s ≤ 2*N := by linarith
  have hu : N ≤ A/(t-s) := by
    apply (le_div_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N by linarith)]
  have hlog := compact_log_bound hn hp h₃ (div_le_div_of_nonneg_right hN hp.le) hu
  have ht' := log_nonneg ((one_le_div hp).mpr h₃)
  have hn' := log_nonneg (show 1 ≤ N by linarith)
  have hw := rpow_le_one hp.le h₁ (by norm_num : (0:ℝ) ≤ 1/3)
  refine (h.2 x s y t hst).trans ?_
  calc
    _ = C * (t-s)^(1/3:ℝ) * (log (2*N/(t-s))^(4/3:ℝ) * log N^(2/3:ℝ)) := by
      unfold N
      ring
    _ ≤ C * 1 * (16 * √(A/(t-s))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw hc.le) hlog (by positivity) (by positivity)
    _ = 16*C*√(A/(t-s)) := by ring
    _ ≤ B+ε*(A/(t-s)) := sqrt_linear_bound (by positivity) he
    _ ≤ η/(t-s) := by
      have hB := (le_div_iff₀ (show 0 < 2*B by positivity)).mp h₂
      rw [← mul_div_assoc,hea]
      field_simp
      linarith only [hB]

end StationaryHorizon
