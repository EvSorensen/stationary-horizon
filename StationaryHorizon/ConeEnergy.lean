import StationaryHorizon.ConeNoise

open Real Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- The excess parabolic cost of visiting an intermediate point with
slope v+w before arriving at a target of slope v. -/
theorem cone_energy {T u : ℝ} (hT : 0 < T) (hu : T < u) (x v w : ℝ) :
    T*w^2 ≤ (x-(x+T*(v+w)))^2/T +
      (x+T*(v+w)-(x+u*v))^2/(u-T) - (x-(x+u*v))^2/u := by
  have h₀ := hT.trans hu
  have h₁ := sub_pos.mpr hu
  have he : (x-(x+T*(v+w)))^2/T + (x+T*(v+w)-(x+u*v))^2/(u-T) -
      (x-(x+u*v))^2/u = T*w^2 + (T*w)^2/(u-T) := by
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem cone_speed {T w A : ℝ} (ht : 1 ≤ T) (ha : 0 < A)
    (he : T*w^2 ≤ A*T^(5/6:ℝ)*(1+|w|)) :
    |w| ≤ (1+2*A)*T^(-(1/12:ℝ)) := by
  have ht' : 0 < T := by linarith
  let d := T^(-(1/12:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have hpow : T^(5/6:ℝ) = T*d^2 := by
    unfold d
    rw [← rpow_mul_natCast ht'.le,show (5/6:ℝ) = 1 + -(1/12)*((2:ℕ):ℝ) by norm_num,
      rpow_add ht', rpow_one]
  rw [hpow] at he
  have hw : |w|^2 ≤ A*d*(d*(1+|w|)) := by
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [he]
  change |w| ≤ (1+2*A)*d
  rcases le_total |w| d with h|h
  · exact h.trans (by nlinarith)
  have hl : d*(1+|w|) ≤ 2*|w| := by nlinarith [mul_le_mul_of_nonneg_right hd' (abs_nonneg w)]
  apply le_of_mul_le_mul_right _ (hd.trans_le h)
  nlinarith only [hw.trans (mul_le_mul_of_nonneg_left hl (mul_pos ha hd).le),
    mul_nonneg hd.le (abs_nonneg w)]

/-- Uniform straightness estimate when the elapsed times have ratio
between two and four. It applies to every maximizing intermediate point. -/
theorem GlobalParabolicBound.cone_step {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (h : GlobalParabolicBound L C) {M T u x s v w : ℝ}
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hx : |x| ≤ M) (hs : |s| ≤ M) (hv : |v| ≤ M)
    (hu : 2*T ≤ u) (hu' : u ≤ 4*T)
    (he : L x s (x+T*(v+w)) (s+T) + L (x+T*(v+w)) (s+T) (x+u*v) (s+u) =
      L x s (x+u*v) (s+u)) :
    |w| ≤ (1+2*(9216*C*M))*T^(-(1/12:ℝ)) := by
  have ht : 0 < T := by linarith
  have hm : 0 < M := by linarith
  have hc := h.1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := cone_box hM hT u x s v w hx hs hv hu hu'
  have ha := h.box_noise hM hT x s (x+T*(v+w)) (s+T) w (by linarith) (by linarith)
    (by linarith only [h₁,h₂,h₅,h₆])
  have hb := h.box_noise hM hT (x+T*(v+w)) (s+T) (x+u*v) (s+u) w (by linarith) (by linarith)
    (by linarith only [h₃,h₄,h₅,h₆])
  have hd := h.box_noise hM hT x s (x+u*v) (s+u) w (by linarith) (by linarith)
    (by linarith only [h₁,h₂,h₃,h₄])
  rw [add_sub_cancel_left] at ha hd
  rw [show s+u-(s+T) = u-T by ring] at hb
  apply cone_speed hT (by positivity)
  refine (cone_energy ht (by linarith : T < u) x v w).trans ?_
  linarith only [he,(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hd).1]

end
end StationaryHorizon
