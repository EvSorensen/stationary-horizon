import StationaryHorizon.ConeEnergy
import StationaryHorizon.Along

open Set Filter Real
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C M T u x s v w : ℝ}

theorem Along.speed_step (he : Along L x s T w u v)
    (h : GlobalParabolicBound L C) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hx : |x| ≤ M) (hs : |s| ≤ M) (hv : |v| ≤ M)
    (hu : 2*T ≤ u) (hu' : u ≤ 4*T) :
    |w-v| ≤ (1+2*(9216*C*M))*T^(-(1/12:ℝ)) := by
  apply h.cone_step hM hT hx hs hv hu hu'
  rw [show v+(w-v) = w by ring]
  exact he

/-- Sum the speed errors across dyadic scales, with no upper limit on
the final time. The constant and threshold are uniform over the box. -/
theorem GlobalParabolicBound.cone_estimate (h : GlobalParabolicBound L C)
    (hm : MetricComposition L) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ x s u v w : ℝ,
      |x| ≤ M → |s| ≤ M → |v|+1 ≤ M → 2*T ≤ u →
      Along L x s T w u v → |w-v| ≤ K*T^(-(1/12:ℝ)) := by
  let p : ℝ := -(1/12)
  let A := 1+2*(9216*C*M)
  let K := A/(1-2^p)
  have hq : (2:ℝ)^p < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by unfold p; norm_num)
  have hq' : 0 < 1-(2:ℝ)^p := sub_pos.mpr hq
  have hc := h.1
  have hm' : 0 < M := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hK : 0 < K := div_pos hA hq'
  have hke : A+K*2^p = K := by
    have he : K*(1-2^p) = A := div_mul_cancel₀ _ hq'.ne'
    linarith
  have hle : A ≤ K := by linarith [mul_pos hK (by positivity : 0 < (2:ℝ)^p)]
  have hlim : Tendsto (fun t : ℝ => K*t^p) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).const_mul K
  obtain ⟨R,hr⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1] with T hR hT
  intro x s u v w hx hs hv hu he
  have ht : 0 < T := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (u/(4*T)) (by norm_num : (1:ℝ) < 2)
  have hb : u ≤ 4*T*2^n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < 4*T)).mp hn).le
  clear hn
  change |w-v| ≤ K*T^p
  induction n generalizing T w with
  | zero =>
    rw [pow_zero,mul_one] at hb
    exact (he.speed_step h hM hT hx hs (by linarith) hu hb).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))
  | succ n ih =>
    by_cases hb' : u ≤ 4*T
    · exact (he.speed_step h hM hT hx hs (by linarith) hu hb').trans
        (mul_le_mul_of_nonneg_right hle (by positivity))
    obtain ⟨z,hz,hz'⟩ := he.split (R := 2*T) hm ht (by linarith) (by linarith)
    have hb'' : u ≤ 4*(2*T)*2^n := by rw [pow_succ] at hb; linarith only [hb]
    have hr' : R ≤ 2*T := by linarith
    have hi : |z-v| ≤ K*(2*T)^p := by
      apply ih <;> first | exact hz' | exact hb'' | linarith
    have hv' : |z| ≤ M := by
      have h₁ : |z| ≤ |z-v|+|v| := by simpa using abs_add_le (z-v) v
      linarith only [hv,h₁,hi,hr _ hr']
    have hzv := hz.speed_step h hM hT hx hs hv' le_rfl (by linarith)
    refine (abs_sub_le w z v).trans ((add_le_add hzv hi).trans_eq ?_)
    change A*T^p+K*(2*T)^p = _
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,← mul_assoc,← add_mul,hke]

end
end StationaryHorizon
