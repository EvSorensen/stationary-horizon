import StationaryHorizon.Drift
import StationaryHorizon.FixedDirection

open Filter MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology

namespace StationaryHorizon

noncomputable section

def extendedPath (p : PinnedPath) (x : ℝ) : EReal := (p x : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- A prescribed direction gives an admissible comparison profile on both tails. -/
theorem HorizonLaws.comparison_profile (h : HorizonLaws P G)
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) (d : ℝ) :
    ∀ᵐ ω ∂P, IsUC (extendedPath (G ω d)) ∧ Basin (extendedPath (G ω d)) d := by
  let W := fun ω => (√2)⁻¹ • ((G ω d).val - linearDriftPath (2*d))
  have hw : IsTwoSidedBrownianReal W P := (h.fixed_direction hd d).2.2
  have hg := brownian_two_sided_ae_linear_growth_provider P (fun _ : Fin 1 => W)
    (fun _ => hw.1) (fun _ => hw.2.1)
  filter_upwards [hg] with ω hω
  have hs : 0 < √2 := by positivity
  have he (x : ℝ) : G ω d x = √2 * W ω x + 2*d*x := by
    change G ω d x = √2 * ((√2)⁻¹ * (G ω d x - 2*d*x)) + 2*d*x
    rw [mul_inv_cancel_left₀ hs.ne', sub_add_cancel]
  constructor
  · refine ⟨(EReal.continuous_coe_iff.mpr (G ω d).val.continuous).upperSemicontinuous,
      ?_, ⟨0,EReal.bot_lt_coe _⟩⟩
    obtain ⟨A,hA,hb⟩ := (hω 1 zero_lt_one).2
    refine ⟨√2*A+1,√2+|2*d|,by positivity,by positivity,fun x => EReal.coe_le_coe_iff.mpr ?_⟩
    rw [he x]
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb 0 x)) hs.le
    have h₂ := le_abs_self (2*d*x)
    rw [abs_mul] at h₂
    linarith only [h₁,h₂]
  have slope (l : Filter ℝ) (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
      Tendsto (slopeAt (extendedPath (G ω d))) l (𝓝 ((2*d : ℝ) : EReal)) := by
    rw [show slopeAt (extendedPath (G ω d)) = _ from funext (slopeAt_real (G ω d).val)]
    apply EReal.tendsto_coe.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R,hR⟩ := (hω (ε / 2 / √2) (by positivity)).1
    filter_upwards [hl.eventually (eventually_ge_atTop (R:ℝ)),
      hl.eventually (eventually_gt_atTop 0)] with x hx hx'
    have hn : x ≠ 0 := abs_pos.mp hx'
    have hb := mul_le_mul_of_nonneg_left (hR 0 x hx) hs.le
    rw [← mul_assoc,mul_div_cancel₀ _ hs.ne'] at hb
    rw [Real.dist_eq,he x,add_div,mul_div_cancel_right₀ _ hn,add_sub_cancel_right,
      abs_div,abs_mul,abs_of_pos hs]
    exact ((div_le_iff₀ hx').mpr hb).trans_lt (half_lt_self hε)
  have ht := slope atTop (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id)
  have hb := slope atBot (tendsto_atTop_mono (fun x : ℝ => neg_le_abs x) tendsto_neg_atBot_atTop)
  apply PrescribedDrift.basin
  rw [PrescribedDrift,ht.limsup_eq,hb.liminf_eq]
  exact ⟨fun hz => by simp [hz],fun hp => ⟨ht,EReal.coe_lt_coe_iff.mpr (by linarith)⟩,
    fun hn => ⟨hb,EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩

end
end StationaryHorizon
