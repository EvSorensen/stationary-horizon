import StationaryHorizon.ExitEnvelope

open Filter Real
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Deterministic content of the landscape estimate in Lemma B.2.
The arguments are ordered as (x,s) followed by (y,t). -/
def GlobalParabolicBound (L : ℝ → ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x s y t : ℝ, s < t →
    let d := t-s
    let N := 2 + exitRadius y s t x
    |L x s y t + (x-y)^2/d| ≤ C * d^(1/3:ℝ) * log (2*N/d)^(4/3:ℝ) * log N^(2/3:ℝ)

theorem exitRadius_le (a s t x : ℝ) :
    exitRadius a s t x ≤ |a| + |x| + |s| + |t| := by
  unfold exitRadius
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [← sq_abs a, ← sq_abs x, ← sq_abs s, ← sq_abs t]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg x),
    mul_nonneg (abs_nonneg s) (by positivity : 0 ≤ |a|+|x|),
    mul_nonneg (abs_nonneg t) (by positivity : 0 ≤ |a|+|x|+|s|)]

theorem log_sq_le_sqrt {u : ℝ} (hu : 1 ≤ u) : (log u)^2 ≤ 16 * √u := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr hp))
  rw [log_sqrt (sqrt_nonneg _), log_sqrt hp.le] at h
  have hl : log u ≤ 4 * √(√u) := by linarith
  calc
    _ ≤ (4 * √(√u))^2 := pow_le_pow_left₀ (log_nonneg hu) hl _
    _ = _ := by rw [mul_pow, sq_sqrt (sqrt_nonneg _)]; norm_num

theorem parabolic_logs {N T : ℝ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hd : T ≤ 2*N) :
    log (2*N/T)^(4/3:ℝ) * log N^(2/3:ℝ) ≤ 16 * √(2*N) := by
  have hN' : 0 < N := by linarith
  have hT' : 0 < T := by linarith
  have hl : log (2*N/T) ≤ log (2*N) :=
    log_le_log (by positivity) (div_le_self (by positivity) hT)
  have hr : log N ≤ log (2*N) := log_le_log hN' (by linarith)
  have h0 := log_nonneg ((one_le_div hT').mpr hd)
  have h1 := log_nonneg (show 1 ≤ N by linarith)
  calc
    _ ≤ log (2*N)^(4/3:ℝ) * log (2*N)^(2/3:ℝ) :=
      mul_le_mul (rpow_le_rpow h0 hl (by norm_num)) (rpow_le_rpow h1 hr (by norm_num))
        (rpow_nonneg h1 _) (rpow_nonneg (h0.trans hl) _)
    _ = (log (2*N))^2 := by
      rw [← rpow_add_of_nonneg (h0.trans hl) (by norm_num) (by norm_num),
        show (4/3:ℝ)+2/3 = (2:ℕ) by norm_num, rpow_natCast]
    _ ≤ _ := log_sq_le_sqrt (by linarith)

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

theorem GlobalParabolicBound.sqrt_error (h : GlobalParabolicBound L C)
    (x s y t : ℝ) (hst : 1 ≤ t-s) :
    |L x s y t + (x-y)^2/(t-s)| ≤
      16*C*(t-s)^(1/3:ℝ) * √(2*(2+exitRadius y s t x)) := by
  let R := exitRadius y s t x
  have hr : 0 ≤ R := sqrt_nonneg _
  have hs : s < t := by linarith
  have hc := h.1
  have hh : R^2 = y^2+x^2+s^2+t^2 := sq_sqrt (by positivity)
  have hT : t-s ≤ 2*(2+R) := by
    have ht : t ≤ R := by nlinarith [sq_nonneg y,sq_nonneg x,sq_nonneg s]
    have hu : -s ≤ R := by nlinarith [sq_nonneg y,sq_nonneg x,sq_nonneg t]
    linarith
  refine (h.2 x s y t hs).trans ?_
  have he := mul_le_mul_of_nonneg_left (parabolic_logs (by linarith) hst hT)
    (by have := sub_pos.mpr hs; positivity : 0 ≤ C*(t-s)^(1/3:ℝ))
  unfold R at he
  linarith only [he]

theorem GlobalParabolicBound.centered_error (h : GlobalParabolicBound L C)
    {a M ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x s y t : ℝ, t-s = T → |s|+|t| ≤ T+M → |y| ≤ a →
      |L x s y t + (x-y)^2/T| ≤ ε * (T+|x|) := by
  have hc := h.1
  have ht : Tendsto (fun T : ℝ => 32*C*T^(-(1/6:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).const_mul (32*C)
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop 1,
    eventually_ge_atTop (2+a+M)] with T hC hT hM
  intro x s y t hd hb hy
  have hT' : 0 < T := by linarith
  have hu := h.sqrt_error x s y t (by linarith)
  rw [hd] at hu
  have hh : √(2*(2+exitRadius y s t x)) ≤ 2*(T+|x|) / √T := by
    rw [le_div_iff₀ (sqrt_pos.mpr hT'), ← sqrt_mul (by unfold exitRadius; positivity)]
    apply sqrt_le_iff.mpr
    have hx : 2+exitRadius y s t x ≤ 2*(T+|x|) := by
      linarith [exitRadius_le y s t x,abs_nonneg x]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hx hT'.le,
      mul_nonneg (abs_nonneg x) (by positivity : 0 ≤ T+|x|)]
  refine hu.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  have hle : 32*C*T^(-(1/6:ℝ)) ≤ ε := le_of_lt hC
  rw [show -(1/6:ℝ) = 1/3 - 1/2 by norm_num, rpow_sub hT', ← sqrt_eq_rpow] at hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ T+|x|))
  exact le_of_eq (by ring)

/-- Uniform comparison with the leading parabola, for either time
endpoint fixed and the other tending to infinity in the appropriate direction. -/
theorem GlobalParabolicBound.exit_error (h : GlobalParabolicBound L C)
    {a ε : ℝ} (ha : 0 < a) (M : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x s y t : ℝ, t-s = T → |s|+|t| ≤ T+M → |y| ≤ a →
      |L x s y t + x^2/T| ≤ ε * (T+|x|) := by
  have he : 0 < ε/2 := by positivity
  filter_upwards [h.centered_error (a := a) (M := M) he, eventually_ge_atTop 1,
    eventually_ge_atTop ((2*a+a^2)/(ε/2))] with T hT h1 h2
  intro x s y t hd hb hy
  have ht : 0 < T := by linarith
  have h₀ := (div_le_iff₀ he).mp h2
  have hh : |(2*x*y-y^2)/T| ≤ ε/2 * (T+|x|) := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    have ha' := pow_le_pow_left₀ (abs_nonneg y) hy 2
    calc
      _ ≤ |2*x*y| + |y^2| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (2*x*y) (-(y^2))
      _ = 2*|x| * |y| + |y|^2 := by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      _ ≤ 2*|x| * a + a^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hy (by positivity)) ha'
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left h₀ (abs_nonneg x),
          mul_le_mul_of_nonneg_left h₀ ht.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg a),
          mul_nonneg (sq_nonneg a) (abs_nonneg x), mul_pos ha ht]
  rw [show L x s y t + x^2/T = L x s y t + (x-y)^2/T + (2*x*y-y^2)/T by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hT x s y t hd hb hy) hh).trans_eq (by ring))

end
end StationaryHorizon
