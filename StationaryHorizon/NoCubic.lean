import StationaryHorizon.VerticalLower

open MeasureTheory ProbabilityTheory Real

namespace StationaryHorizon

/-- At fixed scale, even the positive-displacement endpoint in (C.11)
cannot satisfy the claimed uniform cubic tail. The parameter is 1/2. -/
theorem vertical_not_uniform_cubic (N : ℕ) (hN : 4 ≤ N) (C : ℝ) (hc : 0 < C) :
    ∃ b : ℝ, 0 < b ∧
      ENNReal.ofReal (exp (-C * b^3)) <
        regionLaw (1/2) {p | quadExit p true ⌊(N:ℝ)*(1-1/2)^2⌋₊
          ⌊(N:ℝ)*(1/2)^2 + b*(N:ℝ)^(2/3:ℝ)⌋₊} := by
  let x := (N:ℝ)*(1/2)^2
  let s := (N:ℝ)^(2/3:ℝ)
  let n := ⌊x⌋₊
  let a := 2*(n:ℝ)^2 + (3*n+1)*(x+s)
  have hx : 1 ≤ x := by
    unfold x
    have : (4:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hn : 0 < n := Nat.le_floor (by simpa using hx)
  obtain ⟨b,hb⟩ := exists_gt (max 1 (a/C))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  have hb₀ : 0 < b := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  let m := ⌊x + b*s⌋₊
  have hm : (m:ℝ) ≤ x + b*s := Nat.floor_le (by positivity)
  have h₁ : 2*(n:ℝ)^2 + (3*n+1)*m ≤ a*b := by
    have hw : (m:ℝ) ≤ (x+s)*b := by nlinarith
    have hu := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*(n:ℝ)+1 by positivity)
    have hv := mul_le_mul_of_nonneg_left hb₁.le (show 0 ≤ 2*(n:ℝ)^2 by positivity)
    unfold a
    linarith only [hu,hv]
  have h₂ : a*b < C*b^3 := by
    have ha : a < C*b := by linarith [(div_lt_iff₀ hc).mp hb₂]
    have hu : b ≤ b^2 := by nlinarith
    have hv := mul_le_mul_of_nonneg_left hu hc.le
    have ht := mul_lt_mul_of_pos_right (ha.trans_le hv) hb₀
    linarith only [ht]
  refine ⟨b,hb₀,?_⟩
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  apply lt_of_lt_of_le _ (vertical_lower_bound n m hn)
  apply (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr
  exact exp_lt_exp.mpr (by linarith only [h₁.trans_lt h₂])

end StationaryHorizon
