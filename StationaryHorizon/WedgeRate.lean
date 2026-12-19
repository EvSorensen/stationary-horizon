import StationaryHorizon.ThinStrip
import StationaryHorizon.MiddleBand

open MeasureTheory Set Filter Real
open scoped NNReal Topology

namespace StationaryHorizon

variable {a c ε C : ℝ} {t : ℝ≥0}

theorem thin_wedge (ht : 0 < t) (ha : 0 < a) (he : 0 < ε) :
    √(t:ℝ) * doubleWiener.real (wedge a c t ∩ {p | remaining a t p ≤ ε * √(t:ℝ)}) ≤
      8*a*ε := by
  let u := t / 2
  have hu : 0 < (u:ℝ) := by unfold u; positivity
  have heq : u + u = t := add_halves t
  have h := thin_strip (r := ε * √(t:ℝ)) hu ha (by positivity)
  rw [heq] at h
  have hm : MeasurableSet {w : WienerPath | w ∈ survives t a ∧ a - w t ≤ ε * √(t:ℝ)} :=
    (survives_open _ _).measurableSet.inter (measurableSet_le
      (measurable_const.sub (ContinuousMap.measurable_eval t)) measurable_const)
  have hp : MeasurePreserving Prod.fst doubleWiener wiener := measurePreserving_fst
  rw [← hp.measureReal_preimage hm.nullMeasurableSet] at h
  have hx : (u:ℝ) = (t:ℝ)/2 := by simp [u]
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans h) (sqrt_nonneg _)).trans_eq ?_
  · exact fun _ hw => ⟨hw.1.1,hw.2⟩
  · have h₁ := sq_sqrt hu.le
    have h₂ := sq_sqrt (show 0 ≤ (t:ℝ) by positivity)
    have h₃ : 0 < √(u:ℝ) := by positivity
    field_simp
    rw [h₁,h₂,hx]
    ring

theorem wedge_bound (ht : 0 < t) (ha : 0 < a) (he : 0 < ε) (hC : 0 < C) :
    √(t:ℝ) * doubleWiener.real (wedge a c t) ≤
      8*a*ε + a/C + √(t:ℝ) * doubleWiener.real (middleBand a c ε C t) := by
  let S := wedge a c t ∩ {p | remaining a t p ≤ ε * √(t:ℝ)}
  let T := wedge a c t ∩ {p | C * √(t:ℝ) ≤ remaining a t p}
  have sub : wedge a c t ⊆ (S ∪ T) ∪ middleBand a c ε C t := by
    intro p hp
    rcases le_total (remaining a t p) (ε * √(t:ℝ)) with hl|hl
    · exact .inl (.inl ⟨hp,hl⟩)
    rcases le_total (C * √(t:ℝ)) (remaining a t p) with hr|hr
    · exact .inl (.inr ⟨hp,hr⟩)
    exact .inr ⟨hp,hl,hr⟩
  have hb := (measureReal_mono (μ := doubleWiener) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  apply (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (thin_wedge ht ha he) (wedge_tail_bound ha hC t)) le_rfl

/-- The extra Brownian constraint strictly improves the half-plane
survival rate. An unspecified little-o suffices for the grid argument. -/
theorem wedge_rate (ha : 0 < a) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ≥0 => √(t:ℝ) * doubleWiener.real (wedge a c t)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact .of_forall fun t => hx.trans_le (mul_nonneg (sqrt_nonneg _) measureReal_nonneg)
  intro x hx
  let ε := x/(32*a)
  let C := 4*a/x
  have he : 0 < ε := by unfold ε; positivity
  have hC : 0 < C := by unfold C; positivity
  have h₁ : 8*a*ε = x/4 := by unfold ε; field_simp; ring
  have h₂ : a/C = x/4 := by unfold C; field_simp
  filter_upwards [eventually_gt_atTop (0:ℝ≥0),
    (middleBand_limit a C he hc).eventually (gt_mem_nhds (half_pos hx))] with t ht hw
  exact (wedge_bound ht ha he hC).trans_lt (by
    rw [h₁,h₂]
    linarith only [show √(t:ℝ) * doubleWiener.real (middleBand a c ε C t) < x/2 from hw])

end StationaryHorizon
