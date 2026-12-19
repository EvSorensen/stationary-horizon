import StationaryHorizon.Flip
import StationaryHorizon.Semigroup
import StationaryHorizon.Along

open Set PathLaws.DL.Draft

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C s d D : ℝ}

theorem GlobalParabolicBound.kernel_gain (h : GlobalParabolicBound L C)
    (hd : 0 < d) (hD : 0 < D) (r : ℝ) :
    ∃ A : ℝ, ∀ x y t : ℝ, d ≤ t-s → t-s ≤ D → |y| ≤ r →
      L x s y t - L 0 s y t ≤ A+|x|-(1/(2*D))*x^2 := by
  obtain ⟨B,hB⟩ := h.kernel_upper (s := s) hd hD r
  obtain ⟨A,_,ha⟩ := h.sublinear (s := s) hd hD one_pos
  refine ⟨B+A+r+r^2/d,fun x y t ht hu hy => ?_⟩
  have h₀ := (abs_le.mp (ha 0 y t ht hu)).1
  rw [zero_sub,neg_sq,abs_zero] at h₀
  have h₁ := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at h₁
  have h₂ : y^2/(t-s) ≤ r^2/d :=
    (div_le_div_of_nonneg_left (sq_nonneg y) hd ht).trans
      (div_le_div_of_nonneg_right h₁ hd.le)
  linarith only [h₀,h₂,hy,hB x y t ht hu hy]

/-- Uniform control of all maximizers when the two elapsed times are
bounded above and away from zero, with both endpoints in a compact set. -/
theorem RegularLandscape.middle_bound {g : LandscapeField} (h : RegularLandscape g)
    (hf : RegularLandscape (flipField g)) (hd : 0 < d) (hD : 0 < D) (n r : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x s y t z : ℝ, |x| ≤ r → |y| ≤ r →
      d ≤ n-s → n-s ≤ D → d ≤ t-n → t-n ≤ D →
      landscapeValue g x s z n + landscapeValue g z n y t = landscapeValue g x s y t →
      |z| ≤ M := by
  obtain ⟨_,h₁⟩ := hf.bound
  obtain ⟨_,h₂⟩ := h.bound
  obtain ⟨A,ha⟩ := h₁.kernel_gain (s := -n) hd hD r
  obtain ⟨B,hb⟩ := h₂.kernel_gain (s := n) hd hD r
  have hc : 0 < 1/(2*D) := by positivity
  refine ⟨1+(|A+B|+|(2:ℝ)|)/(1/(2*D)),by positivity,?_⟩
  intro x s y t z hx hy hs hs' ht ht' hz
  have hsn := sub_pos.mp (hd.trans_le hs)
  have hnt := sub_pos.mp (hd.trans_le ht)
  have h₀ := h.metric.triangle hsn hnt x 0 y
  have hl := ha (-z) (-x) (-s) (by linarith) (by linarith) (by rwa [abs_neg])
  simp only [flip_value g (neg_lt_neg hsn),neg_neg,neg_zero,abs_neg,neg_sq] at hl
  apply quadratic_radius hc (abs_nonneg z)
  rw [sq_abs]
  linarith only [hl,hb z y t ht ht' hy,h₀,hz,mul_nonneg hc.le (sq_nonneg z)]

end
end StationaryHorizon
