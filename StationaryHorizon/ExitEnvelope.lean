import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Filter Real
open scoped Topology

namespace StationaryHorizon

noncomputable section

def exitRadius (a s t x : ℝ) := √(a^2+x^2+s^2+t^2)

/-- The envelope F in the proof of Lemma B.6. -/
def exitEnvelope (C a s t x : ℝ) :=
  C * (t-s) ^ (1/3:ℝ) * (log (2 * exitRadius a s t x + 4))^2

theorem exitRadius_bounds {a : ℝ} (ha : 0 < a) (s t x : ℝ) :
    0 < exitRadius a s t x ∧ |x| ≤ exitRadius a s t x ∧
    t-s ≤ 2 * exitRadius a s t x + 4 := by
  have hp : 0 < a^2+x^2+s^2+t^2 := by positivity
  have h : 0 < exitRadius a s t x := sqrt_pos.mpr hp
  have he : (exitRadius a s t x)^2 = a^2+x^2+s^2+t^2 := sq_sqrt hp.le
  refine ⟨h, ?_, ?_⟩
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg s, sq_nonneg t]
  · have ht : t ≤ exitRadius a s t x := by nlinarith [sq_nonneg a, sq_nonneg s, sq_nonneg x]
    have hs : -s ≤ exitRadius a s t x := by nlinarith [sq_nonneg a, sq_nonneg t, sq_nonneg x]
    linarith

theorem exitEnvelope_deriv (C : ℝ) {a : ℝ} (ha : 0 < a) (s t x : ℝ) :
    deriv (exitEnvelope C a s t) x =
      4*C*(t-s)^(1/3:ℝ) * (x / exitRadius a s t x) *
        (log (2 * exitRadius a s t x + 4) / (2 * exitRadius a s t x + 4)) := by
  have hd := (((((hasDerivAt_id' x).pow 2).const_add (a^2)).add_const
    (s^2)).add_const (t^2)).sqrt (by dsimp; positivity)
  have hl := (((hd.const_mul 2).add_const 4).log (by dsimp; positivity)).pow 2
  have he := (hl.const_mul (C*(t-s)^(1/3:ℝ))).deriv
  unfold exitEnvelope exitRadius
  refine he.trans ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  ring

theorem exitEnvelope_bound {C a s t : ℝ} (hC : 0 < C) (ha : 0 < a) (hst : s < t) (x : ℝ) :
    |deriv (exitEnvelope C a s t) x| ≤ 8*C*(t-s)^(-(1/6:ℝ)) := by
  obtain ⟨hr,hx,ht⟩ := exitRadius_bounds ha s t x
  let u := 2 * exitRadius a s t x + 4
  have hu : 1 < u := by unfold u; linarith
  have hu' := zero_lt_one.trans hu
  have hs := sub_pos.mpr hst
  have hl : log u ≤ 2 * √u := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hu')
    rw [log_sqrt hu'.le] at h
    linarith
  have hratio : log u / u ≤ 2 / √(t-s) := calc
    _ ≤ 2 * √u / u := div_le_div_of_nonneg_right hl hu'.le
    _ = 2 / √u := by
      rw [div_eq_div_iff (ne_of_gt hu') (ne_of_gt (sqrt_pos.mpr hu')), mul_assoc,
        mul_self_sqrt hu'.le]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hs) (sqrt_le_sqrt ht)
  rw [exitEnvelope_deriv C ha]
  change |4*C*(t-s)^(1/3:ℝ) * (x / exitRadius a s t x) * (log u / u)| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4*C*(t-s)^(1/3:ℝ)),
    abs_div, abs_of_pos hr, abs_of_pos (div_pos (log_pos hu) hu')]
  have hz : |x| / exitRadius a s t x ≤ 1 := (div_le_one hr).mpr hx
  calc
    _ ≤ 4*C*(t-s)^(1/3:ℝ) * 1 * (2 / √(t-s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity)) hratio
        (div_pos (log_pos hu) hu').le (by positivity)
    _ = _ := by
      rw [show -(1/6:ℝ) = 1/3 - 1/2 by norm_num, rpow_sub hs, sqrt_eq_rpow]
      ring

/-- Lemma B.7. The threshold works simultaneously for all x. -/
theorem exitEnvelope_uniform {C a ε : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hε : 0 < ε) (s : ℝ) :
    ∃ T > s, ∀ t > T, ∀ x : ℝ, |deriv (exitEnvelope C a s t) x| < ε ∧
      (0 < x → 0 < deriv (exitEnvelope C a s t) x) ∧
      (x < 0 → deriv (exitEnvelope C a s t) x < 0) := by
  have ht : Tendsto (fun t : ℝ => 8*C*(t-s)^(-(1/6:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, sub_eq_add_neg, id_eq] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp
        (tendsto_atTop_add_const_right _ (-s) tendsto_id)).const_mul (8*C)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨max T (s+1), lt_max_of_lt_right (by linarith), fun t h x => ?_⟩
  have hst : s < t := by linarith [le_max_right T (s+1)]
  have hs := sub_pos.mpr hst
  have hr := (exitRadius_bounds ha s t x).1
  have hl : 0 < log (2*exitRadius a s t x + 4) := log_pos (by linarith)
  refine ⟨(exitEnvelope_bound hC ha hst x).trans_lt (hT _ ((le_max_left _ _).trans h.le)), ?_⟩
  rw [exitEnvelope_deriv C ha]
  constructor
  · intro hx
    positivity
  · intro hx
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos hx hr)) (div_pos hl (by positivity))

end
end StationaryHorizon
