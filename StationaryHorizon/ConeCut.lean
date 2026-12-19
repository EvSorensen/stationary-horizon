import StationaryHorizon.Cone

open Filter Set Real
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

/-- A narrow cone of distant targets crosses a wider cone at time T.
The same threshold works throughout the starting window. -/
theorem GlobalParabolicBound.cone_cut (h : GlobalParabolicBound L C)
    (hm : MetricComposition L) (a d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x u v z : ℝ, |x| ≤ a → 2*T ≤ u → |v-d| ≤ ε →
      L x 0 z T + L z T (u*v) u = L x 0 (u*v) u → |z/T-d| ≤ 2*ε := by
  let M := |a|+|d|+ε+2
  have hM : 1 ≤ M := by unfold M; linarith [abs_nonneg d,abs_nonneg a]
  obtain ⟨K,_,hk⟩ := h.cone_estimate hm hM
  have hlim : Tendsto (fun t : ℝ => K*t^(-(1/12:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).const_mul K
  let b := min (ε/4) 1
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [hk,hlim.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0,
    eventually_ge_atTop (a/b)] with T hK hsmall ht ha
  intro x u v z hx hu hv hz
  have ht' : T ≤ u := by linarith
  have hu' := ht.trans_le ht'
  have hxt : |x/T| ≤ b := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [hx,(div_le_iff₀ hb).mp ha]
  have hxu : |x/u| ≤ b := by
    rw [abs_div,abs_of_pos hu',div_le_iff₀ hu']
    linarith only [hx,(div_le_iff₀ hb).mp ha,mul_le_mul_of_nonneg_left ht' hb.le]
  have hm₁ : |x| ≤ M := by unfold M; linarith [le_abs_self a,abs_nonneg d]
  have hm₂ : |v-x/u|+1 ≤ M := by
    have h₁ : |v| ≤ |v-d|+|d| := by simpa using abs_add_le (v-d) d
    have h₂ : |v-x/u| ≤ |v|+|x/u| := by simpa [sub_eq_add_neg] using abs_add_le v (-(x/u))
    unfold M
    linarith only [h₁,hv,h₂,hxu,show b ≤ 1 from min_le_right _ _,abs_nonneg a]
  have ha' : Along L x 0 T ((z-x)/T) u (v-x/u) := by
    rw [Along,zero_add,zero_add,mul_div_cancel₀ _ ht.ne',mul_sub,mul_div_cancel₀ _ hu'.ne',
      show x+(z-x) = z by ring,show x+(u*v-x) = u*v by ring]
    exact hz
  have hstep := (hK x 0 u _ _ hm₁ (by rw [abs_zero]; linarith) hm₂ hu ha').trans hsmall.le
  rw [sub_div] at hstep
  apply abs_le.mpr
  have h₁ := abs_le.mp hxt
  have h₂ := abs_le.mp hxu
  have h₃ := abs_le.mp hv
  have h₄ := abs_le.mp hstep
  constructor <;> linarith only [h₁,h₂,h₃,h₄,show b ≤ ε/4 from min_le_left _ _]

end
end StationaryHorizon
