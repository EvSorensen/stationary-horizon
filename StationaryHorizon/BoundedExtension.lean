import StationaryHorizon.MiddleBound
import StationaryHorizon.LineLimit
import StationaryHorizon.Cone

open Set Filter Real PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}

/-- Any maximizing point at time n can be extended through the later
time s+T with uniformly bounded speed from the starting point. -/
theorem GlobalParabolicBound.bounded_extension (h : GlobalParabolicBound L C)
    (hm : MetricComposition L) (a : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ u : ℝ in atTop, ∀ x s n z v : ℝ,
      |x| ≤ a → |s| ≤ a → |v| ≤ D → s < n → n < s+T →
      L x s z n + L z n (u*v) u = L x s (u*v) u →
      ∃ y, |y| ≤ a+T*(4*D+1) ∧ L x s z n + L z n y (s+T) = L x s y (s+T) := by
  let M := |a|+4*D+1
  have hM : 1 ≤ M := by unfold M; linarith [abs_nonneg a]
  obtain ⟨K,_,hk⟩ := h.cone_estimate hm hM
  have hlim : Tendsto (fun t : ℝ => K*t^(-(1/12:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).const_mul K
  filter_upwards [hk,hlim.eventually (gt_mem_nhds one_pos),eventually_gt_atTop 0] with T hK h₁ ht
  filter_upwards [cone_coordinate_change a 0 (show 0 < 4*D by positivity),
    eventually_ge_atTop (2*T+a)] with u hu hu'
  intro x s n z v hx hs hv hsn hn hz
  obtain ⟨hU,hr⟩ := hu x s v hx hs (by rw [sub_zero]; linarith)
  have hsu := (le_abs_self s).trans hs
  have hp := sub_pos.mpr (hsu.trans_lt hU)
  have hn' := sub_pos.mpr hsn
  let r := (u*v-x)/(u-s)
  rw [sub_zero] at hr
  have he : Along L x s (n-s) ((z-x)/(n-s)) (u-s) r := by
    rw [Along,show r = (u*v-x)/(u-s) from rfl,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hn'.ne',
      show x+(z-x) = z by ring,show s+(n-s) = n by ring,
      show x+(u*v-x) = u*v by ring,show s+(u-s) = u by ring]
    exact hz
  obtain ⟨w,hw,hw'⟩ := he.split (R := T) hm hn' (by linarith) (by linarith)
  have hM' : a ≤ M := by unfold M; linarith [le_abs_self a]
  have hb := (hK x s (u-s) r w (hx.trans hM') (hs.trans hM')
    (by unfold M r; linarith [abs_nonneg a]) (by linarith) hw').trans h₁.le
  have hw₀ : |w| ≤ 4*D+1 := by
    have hh : |w| ≤ |w-r|+|r| := by simpa using abs_add_le (w-r) r
    change |r| ≤ 4*D at hr
    linarith only [hh,hb,hr]
  refine ⟨x+T*w, (abs_add_le _ _).trans ?_,?_⟩
  · rw [abs_mul,abs_of_pos ht]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hw₀ ht.le)
  · rw [Along,mul_div_cancel₀ _ hn'.ne',show x+(z-x) = z by ring,
      show s+(n-s) = n by ring] at hw
    exact hw

end
end StationaryHorizon
