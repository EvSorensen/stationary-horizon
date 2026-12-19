import StationaryHorizon.Sublinear

namespace StationaryHorizon

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C a : ℝ}

/-- Compare two starts strictly before the box. For the farther start
the quadratic penalty is at most half the penalty from the nearer one.
The constants are independent of the time within the box. -/
theorem GlobalParabolicBound.early_times (h : GlobalParabolicBound L C) (ha : 0 ≤ a) :
    ∃ K : ℝ, ∀ x s z t : ℝ, |x| ≤ a → |s| ≤ a → |t| ≤ a →
      L 0 (-(5*a+2)) z t + L 0 (-(a+1)) x s - L 0 (-(a+1)) z t ≥
        z^2/(2*(2*a+1)) - 2*|z| - K := by
  let D := 2*a+1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨A,_,ha'⟩ := h.sublinear (s := -(a+1)) one_pos hd one_pos
  obtain ⟨B,_,hb'⟩ := h.sublinear (s := -(5*a+2)) (show 0 < 2*D by positivity)
    (show 0 < 6*a+2 by positivity) one_pos
  refine ⟨2*A+B+a+a^2,fun x s z t hx hs ht => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  obtain ⟨hl',hu'⟩ := abs_le.mp hs
  have h₁ : 1 ≤ s-(-(a+1)) := by linarith
  have h₂ : t-(-(a+1)) ≤ D := by unfold D; linarith
  have h₃ : 2*D ≤ t-(-(5*a+2)) := by unfold D; linarith
  have hL := (abs_le.mp (ha' 0 x s h₁ (by unfold D; linarith))).1
  have hR := (abs_le.mp (ha' 0 z t (by linarith) h₂)).2
  have hB := (abs_le.mp (hb' 0 z t h₃ (by linarith))).1
  simp only [abs_zero,zero_add,one_mul,zero_sub,neg_sq] at hL hR hB
  have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hx'
  have hx'' := div_le_div_of_nonneg_left (sq_nonneg x) one_pos h₁
  rw [div_one] at hx''
  have hz := div_le_div_of_nonneg_left (sq_nonneg z) (show 0 < t-(-(a+1)) by linarith) h₂
  have hz' := div_le_div_of_nonneg_left (sq_nonneg z) (show 0 < 2*D by positivity) h₃
  have he : z^2/D = 2*(z^2/(2*D)) := by field_simp
  change _ ≥ z^2/(2*D) - 2*|z| - _
  linarith only [hL,hR,hB,hx,hx',hx'',hz,hz',he]

end StationaryHorizon
