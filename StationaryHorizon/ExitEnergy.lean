import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace StationaryHorizon

/-- After dividing space and height by elapsed time, a linear error
cannot compensate for a fixed quadratic deficit. -/
theorem exit_energy_gap (ξ w δ : ℝ) (hδ : 0 < δ) (hw : w = ξ ∨ w^2 < ξ^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : ℝ, δ ≤ |v-ξ| →
      2*w*v - v^2 + η*(1+|v|) < ξ^2 - η := by
  let d := if w = ξ then δ^2 else ξ^2 - w^2
  have hd : 0 < d := by
    unfold d
    split_ifs with he
    · positivity
    · exact sub_pos.mpr (hw.resolve_left he)
  let η := min (1/4) (d/(4*(3+|w|)))
  have he : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1/4 := min_le_left _ _
  have h₂ : η * (3 + |w|) ≤ d/4 := by
    have ha := (le_div_iff₀ (by positivity : 0 < 4 * (3 + |w|))).mp
      (show η ≤ d / (4*(3+|w|)) from min_le_right _ _)
    linarith
  refine ⟨η, he, fun v hv => ?_⟩
  have hb : d ≤ ξ^2 - w^2 + (v-w)^2 := by
    unfold d
    split_ifs with h
    · rw [h, sub_self, zero_add]
      nlinarith [sq_abs (v-ξ)]
    · linarith [sq_nonneg (v-w)]
  have hgap : 0 ≤ ξ^2 - w^2 := by
    rcases hw with rfl | h <;> linarith
  have hv' : |v| ≤ |w| + 1 + (v-w)^2 := by
    have ht : |v| ≤ |v-w| + |w| := by simpa using abs_add_le (v-w) w
    nlinarith [sq_nonneg (|v-w| - 1),sq_abs (v-w),abs_nonneg (v-w)]
  have h₃ := mul_le_mul_of_nonneg_left hv' he.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v-w))
  linarith only [hd,hgap,hb,h₂,h₃,h₄]

/-- The two competing slopes may represent the positive and negative
half-lines. Only the target slope may attain the leading height. -/
theorem exit_energy_localization (ξ w δ : ℝ) (hδ : 0 < δ) (hw : w = ξ ∨ w^2 < ξ^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ T x m : ℝ, 0 < T →
      (ξ^2 - η)*T ≤ m →
      m ≤ max (2*ξ*x) (2*w*x) - x^2/T + η*(T+|x|) → |x/T-ξ| < δ := by
  obtain ⟨u,hu,hu'⟩ := exit_energy_gap ξ ξ δ hδ (.inl rfl)
  obtain ⟨v,hv,hv'⟩ := exit_energy_gap ξ w δ hδ hw
  let η := min u v
  have he : 0 < η := lt_min hu hv
  refine ⟨η, he, fun T x m hT hl hh => ?_⟩
  by_contra! h
  have hbound (c r : ℝ) (hr : η ≤ r)
      (hc : 2*c*(x/T) - (x/T)^2 + r*(1+|x/T|) < ξ^2 - r) :
      2*c*x - x^2/T + η*(T+|x|) < (ξ^2 - η)*T := by
    have hs := mul_lt_mul_of_pos_right hc hT
    rw [abs_div, abs_of_pos hT,
      show (2*c*(x/T) - (x/T)^2 + r*(1+|x|/T))*T =
        2*c*x - x^2/T + r*(T+|x|) by field_simp] at hs
    linarith only [hs, mul_le_mul_of_nonneg_right hr hT.le,
      mul_le_mul_of_nonneg_right hr (abs_nonneg x)]
  rcases le_total (2*ξ*x) (2*w*x) with hle|hle
  · rw [max_eq_right hle] at hh
    exact (hbound w v (min_le_right _ _) (hv' _ h)).not_ge (hl.trans hh)
  · rw [max_eq_left hle] at hh
    exact (hbound ξ u (min_le_left _ _) (hu' _ h)).not_ge (hl.trans hh)

end StationaryHorizon
