import StationaryHorizon.WedgeDecay

open MeasureTheory Set Filter Real
open scoped NNReal Topology

namespace StationaryHorizon

/-- The mass cannot lose a fixed positive amount on arbitrarily late
doublings. Therefore the survival probability in every fixed diffusive
band is little-o of the half-plane survival scale. -/
theorem middleBand_limit (a C : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ≥0 => √(t:ℝ) * doubleWiener.real (middleBand a c ε C t))
      atTop (𝓝 0) := by
  have h₀ := exitBlock_pos he c C
  let S := range (wedgeMass a c)
  have hb : BddBelow S := ⟨0,by rintro _ ⟨t,rfl⟩; exact wedgeMass_nonneg _ _ _⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact .of_forall fun t => hx.trans_le (mul_nonneg (sqrt_nonneg _) measureReal_nonneg)
  intro x hx
  have hh : 0 < x * (doubleWiener.real (exitBlock ε c C) * (ε/2)) :=
    mul_pos hx (mul_pos h₀ (half_pos he))
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (s := S) (range_nonempty _)
    (lt_add_of_pos_right (sInf S) hh)
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop 0] with t hut ht
  have h₁ := wedgeMass_antitone a c hut
  have h₂ : sInf S ≤ wedgeMass a c (t+t) := csInf_le hb (mem_range_self _)
  have h₃ := (mul_le_mul_of_nonneg_right (lostBand_probability (a := a) (C := C) ht he hc)
    (show 0 ≤ ε/2 * √(t:ℝ) by positivity)).trans (wedgeMass_loss a c ε t)
  apply lt_of_mul_lt_mul_right _ (mul_pos h₀ (half_pos he)).le
  linarith only [h₁,h₂,h₃,hu]

theorem wedge_tail_bound {a c C : ℝ} (ha : 0 < a) (hC : 0 < C) (t : ℝ≥0) :
    √(t:ℝ) * doubleWiener.real (wedge a c t ∩ {p | C*√(t:ℝ) ≤ remaining a t p}) ≤ a/C := by
  let S := wedge a c t ∩ {p | C*√(t:ℝ) ≤ remaining a t p}
  have hm : MeasurableSet S := (wedge_measurable _ _ _).inter
    (measurableSet_le measurable_const (measurable_remaining _ _))
  have hi := remaining_integrable a t
  have h₁ : doubleWiener.real S * (C*√(t:ℝ)) ≤ ∫ p in S, remaining a t p ∂doubleWiener :=
    setIntegral_ge_of_const_le hm (measure_ne_top _ _) (fun p hp => hp.2) hi.integrableOn
  have h₂ : (∫ p in S, remaining a t p ∂doubleWiener) ≤ wedgeMass a c t :=
    setIntegral_mono_set hi.integrableOn
      (ae_restrict_of_forall_mem (wedge_measurable _ _ _) (fun _ hp => (wedge_pos hp).le))
      (Eventually.of_forall fun _ hp => hp.1)
  apply (le_div_iff₀ hC).mpr
  exact le_trans (le_of_eq (by ring)) (h₁.trans (h₂.trans (wedgeMass_le ha c t)))

end StationaryHorizon
