import StationaryHorizon.LandscapeNoise

open Filter Real Set
open scoped Topology

namespace StationaryHorizon

/-- Convert a square-root error to a bound with arbitrary positive
linear coefficient. -/
theorem sqrt_linear_bound {K U ε : ℝ} (hu : 0 ≤ U) (he : 0 < ε) :
    K * √U ≤ K^2/(4*ε) + ε*U := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (K-2*ε*√U),congrArg (fun v => ε^2*v) (sq_sqrt hu)]

theorem compact_log_bound {N T U : ℝ} (hN : 2 ≤ N) (hT : 0 < T)
    (hd : T ≤ 2*N) (hl : 2*N/T ≤ U) (hr : N ≤ U) :
    log (2*N/T)^(4/3:ℝ) * log N^(2/3:ℝ) ≤ 16 * √U := by
  have hN' : 0 < N := by linarith
  have h0 := log_nonneg ((one_le_div hT).mpr hd)
  have h1 := log_nonneg (show 1 ≤ N by linarith)
  have h₂ := log_le_log (by positivity : 0 < 2*N/T) hl
  have h₃ := log_le_log hN' hr
  calc
    _ ≤ log U^(4/3:ℝ) * log U^(2/3:ℝ) :=
      mul_le_mul (rpow_le_rpow h0 h₂ (by norm_num)) (rpow_le_rpow h1 h₃ (by norm_num))
        (rpow_nonneg h1 _) (rpow_nonneg (h0.trans h₂) _)
    _ = (log U)^2 := by
      rw [← rpow_add_of_nonneg (h0.trans h₂) (by norm_num) (by norm_num),
        show (4/3:ℝ)+2/3 = (2:ℕ) by norm_num, rpow_natCast]
    _ ≤ _ := log_sq_le_sqrt (by linarith)

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

/-- On bounded time intervals separated from the diagonal the centered
landscape is sublinear, uniformly in both spatial coordinates. -/
theorem GlobalParabolicBound.sublinear (h : GlobalParabolicBound L C)
    {s d D ε : ℝ} (hd : 0 < d) (hD : 0 < D) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y t : ℝ, d ≤ t-s → t-s ≤ D →
      |L x s y t + (x-y)^2/(t-s)| ≤ A + ε*(|x|+|y|) := by
  have hc := h.1
  let q := 1+2/d
  let K := 16*C*D^(1/3:ℝ)
  let m := ε/q
  have hq : 0 < q := by unfold q; positivity
  have hm : 0 < m := div_pos he hq
  have hm' : m*q = ε := div_mul_cancel₀ _ hq.ne'
  refine ⟨K^2/(4*m) + ε*(2+2*|s|+D),by positivity,fun x y t ht hT => ?_⟩
  let R := exitRadius y s t x
  let N := 2+R
  let U := q*(2+2*|s|+D+(|x|+|y|))
  have hup : 0 < U := by unfold U; positivity
  have hr : 0 ≤ R := sqrt_nonneg _
  have hn : 2 ≤ N := by unfold N; linarith
  have hh : R^2 = y^2+x^2+s^2+t^2 := sq_sqrt (by positivity)
  have hdt : 0 < t-s := hd.trans_le ht
  have hR : t-s ≤ 2*N := by
    unfold N
    have ht' : t ≤ R := by nlinarith [sq_nonneg y,sq_nonneg x,sq_nonneg s]
    have hs' : -s ≤ R := by nlinarith [sq_nonneg y,sq_nonneg x,sq_nonneg t]
    linarith
  have ht' : |t| ≤ |s| + D := by
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le s,le_abs_self s]
  have hN : N ≤ 2+2*|s|+D+(|x|+|y|) := by
    unfold N R
    linarith [exitRadius_le y s t x]
  have hNU : q*N ≤ U := mul_le_mul_of_nonneg_left hN hq.le
  have hu₁ : N ≤ U :=
    le_trans (le_mul_of_one_le_left (by linarith : 0 ≤ N)
      (by unfold q; exact le_add_of_nonneg_right (by positivity))) hNU
  have hu₂ : 2*N/(t-s) ≤ U := calc
    _ ≤ 2*N/d := div_le_div_of_nonneg_left (by linarith) hd ht
    _ = 2/d*N := by ring
    _ ≤ q*N := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by linarith)
    _ ≤ _ := hNU
  have hlog := compact_log_bound hn hdt hR hu₂ hu₁
  have hsmall := sqrt_linear_bound (K := K) hup.le hm
  have ht₀ : 0 ≤ log (2*N/(t-s)) := log_nonneg ((one_le_div hdt).mpr hR)
  have hn₀ : 0 ≤ log N := log_nonneg (by linarith)
  refine (h.2 x s y t (sub_pos.mp hdt)).trans ?_
  change C * (t-s)^(1/3:ℝ) * log (2*N/(t-s))^(4/3:ℝ) * log N^(2/3:ℝ) ≤ _
  calc
    _ = C * (t-s)^(1/3:ℝ) * (log (2*N/(t-s))^(4/3:ℝ) * log N^(2/3:ℝ)) := by ring
    _ ≤ C * D^(1/3:ℝ) * (16 * √U) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hdt.le hT (by norm_num)) hc.le)
        hlog (by positivity) (by positivity)
    _ = K * √U := by unfold K; ring
    _ ≤ _ := hsmall.trans_eq (by unfold U; rw [← mul_assoc m, hm']; ring)

end StationaryHorizon
