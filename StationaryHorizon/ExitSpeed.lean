import StationaryHorizon.Basin
import StationaryHorizon.ExitEnergy

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {f : ℝ → EReal} {ξ : ℝ}

/-- A point giving a lower bound for the maximum in the presence of a
small perturbation with at most linear growth. At speed zero the point
can be any point of the finite domain. -/
theorem Basin.test_point (h : Basin f ξ) (hf : IsUC f) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in atTop, ∃ x z : ℝ, (z : EReal) ≤ f x ∧
      (ξ^2 - η)*T ≤ z - x^2/T - ε*(T+|x|) := by
  by_cases hz : ξ = 0
  · subst ξ
    obtain ⟨x,z,hx⟩ := hf.finite_point
    have he : 0 < η/2 := by positivity
    refine ⟨η/2,he,?_⟩
    filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop ((x^2 + η/2*|x| - z)/(η/2))] with T hT h
    refine ⟨x,z,hx.ge,?_⟩
    linarith only [(div_le_iff₀ he).mp h,div_le_self (sq_nonneg x) hT]
  let ε := η / (1+2*|ξ|)
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε * (1+2*|ξ|) = η := div_mul_cancel₀ _ (by positivity)
  have he' : ∀ᶠ T : ℝ in atTop,
      ((2*ξ*(ξ*T) - ε*|ξ*T| : ℝ) : EReal) ≤ f (ξ*T) := by
    rcases lt_or_gt_of_ne hz with hn | hp
    · have ht : Tendsto (fun T : ℝ => ξ*T) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg hn
      filter_upwards [ht.eventually ((h.2.2 hn).1 ε he),eventually_gt_atTop 0] with T hT h0
      rw [abs_of_neg (mul_neg_of_neg_of_pos hn h0),
        show 2*ξ*(ξ*T) - ε* -(ξ*T) = (2*ξ+ε)*(ξ*T) by ring]
      exact hT.1
    · have ht : Tendsto (fun T : ℝ => ξ*T) atTop atTop := tendsto_id.const_mul_atTop hp
      filter_upwards [ht.eventually ((h.2.1 hp).1 ε he),eventually_gt_atTop 0] with T hT h0
      rw [abs_of_pos (mul_pos hp h0),
        show 2*ξ*(ξ*T) - ε*(ξ*T) = (2*ξ-ε)*(ξ*T) by ring]
      exact hT.1
  refine ⟨ε,he,?_⟩
  filter_upwards [he',eventually_gt_atTop 0] with T hT ht
  refine ⟨ξ*T,_,hT,?_⟩
  rw [abs_mul, abs_of_pos ht, show (ξ*T)^2/T = ξ^2*T by field_simp]
  linarith only [congrArg (· * T) hh]

/-- Pointwise maximizers are defined by comparison with every point of
the hypograph, so the formula also covers data with values −∞. -/
def IsExitPoint (f : ℝ → EReal) (K : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ z : ℝ, f x = z ∧ ∀ u v : ℝ, (v : EReal) ≤ f u → v + K u ≤ z + K x

/-- Every maximizer has the prescribed speed, uniformly over all kernels
satisfying the stated error estimate. -/
theorem Basin.exit_speed (h : Basin f ξ) (hf : IsUC f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in atTop, ∀ K : ℝ → ℝ,
      (∀ x : ℝ, |K x + x^2/T| ≤ ε*(T+|x|)) → ∀ x, IsExitPoint f K x → |x/T-ξ| < δ := by
  obtain ⟨w,hw,hu⟩ := h.linear_upper hf
  obtain ⟨η,hη,hgap⟩ := exit_energy_localization ξ w δ hδ hw
  obtain ⟨u,hu',hl⟩ := h.test_point hf hη
  have he : 0 < η/2 := by positivity
  obtain ⟨A,hA⟩ := hu _ he
  let ε := min u (η/2)
  refine ⟨ε,lt_min hu' he,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0,eventually_ge_atTop (A/(η/2))] with T hT ht ha
  intro K hK x hx
  obtain ⟨z,hz,hm⟩ := hx
  obtain ⟨y,v,hv,hy⟩ := hT
  refine hgap T x (z + K x) ht ?_ ?_
  · have hb := mul_le_mul_of_nonneg_right (show ε ≤ u from min_le_left _ _)
      (by positivity : 0 ≤ T+|y|)
    linarith only [hy,hb,(abs_le.mp (hK y)).1,hm y v hv]
  · have hb := mul_le_mul_of_nonneg_right (show ε ≤ η/2 from min_le_right _ _)
      (by positivity : 0 ≤ T+|x|)
    have hub := EReal.coe_le_coe_iff.mp (hz.ge.trans (hA x))
    linarith only [hub,hb,(abs_le.mp (hK x)).2,(div_le_iff₀ he).mp ha,
      mul_nonneg hη.le ht.le]

end StationaryHorizon
