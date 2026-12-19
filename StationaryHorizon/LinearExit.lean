import StationaryHorizon.ExitSpeed
import StationaryHorizon.LandscapeNoise
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

def ExitWindow (L : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → EReal) (a s t : ℝ) :=
  {x | ∃ y : ℝ, |y| ≤ a ∧ IsExitPoint f (fun u => L u s y t) x}

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {f : ℝ → EReal} {C ξ ε a : ℝ}

/-- A uniform estimate for either choice of fixed time endpoint.
The reference clock differs from the elapsed time by a constant. -/
theorem GlobalParabolicBound.linear_exit (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hb : Basin f ξ) (ha : 0 < a) (he : 0 < ε) (M b : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ s t, t-s = T → |s|+|t| ≤ T+M →
      ExitWindow L f a s t ⊆ Icc ((ξ-ε)*(T+b)) ((ξ+ε)*(T+b)) := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨δ,hδ,hs⟩ := hb.exit_speed hf he'
  filter_upwards [hs,h.exit_error ha M hδ,eventually_gt_atTop 0,
    eventually_ge_atTop (((ξ-ε)*b)/(ε/2)),
    eventually_ge_atTop ((-(ξ+ε)*b)/(ε/2))] with T hu hn ht hl hr
  intro s t hd hm x hx
  obtain ⟨y,hy,hx⟩ := hx
  have hx' := hu (fun u => L u s y t) (fun u => hn u s y t hd hm hy) x hx
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx'
  have h₃ := (lt_div_iff₀ ht).mp (show ξ-ε/2 < x/T by linarith)
  have h₄ := (div_lt_iff₀ ht).mp (show x/T < ξ+ε/2 by linarith)
  exact ⟨by linarith only [h₃,(div_le_iff₀ he').mp hl],
    by linarith only [h₄,(div_le_iff₀ he').mp hr]⟩

theorem GlobalParabolicBound.forward_exit (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hb : Basin f ξ) (ha : 0 < a) (he : 0 < ε) (s : ℝ) :
    ∀ᶠ t : ℝ in atTop, ExitWindow L f a s t ⊆ Icc ((ξ-ε)*t) ((ξ+ε)*t) := by
  have ht : Tendsto (fun t : ℝ => t-s) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right _ (-s) tendsto_id
  filter_upwards [ht.eventually (h.linear_exit hf hb ha he (2*|s|) s),eventually_ge_atTop 0]
    with t hu h0
  have h₁ : |s|+|t| ≤ t-s+2*|s| := by rw [abs_of_nonneg h0]; linarith [le_abs_self s]
  simpa only [sub_add_cancel] using hu s t rfl h₁

theorem GlobalParabolicBound.backward_exit (h : GlobalParabolicBound L C)
    (hf : IsUC f) (hb : Basin f ξ) (ha : 0 < a) (he : 0 < ε) (t : ℝ) :
    ∀ᶠ s : ℝ in atBot, ExitWindow L f a s t ⊆ Icc (-(ξ-ε)*s) (-(ξ+ε)*s) := by
  have ht : Tendsto (fun s : ℝ => t-s) atBot atTop := by
    simpa only [sub_eq_add_neg,add_comm] using tendsto_atTop_add_const_right _ t
      (show Tendsto (fun s : ℝ => -s) atBot atTop from tendsto_neg_atBot_atTop)
  filter_upwards [ht.eventually (h.linear_exit hf hb ha he (2*|t|) (-t)),eventually_le_atBot 0]
    with s hu h0
  have h₁ : |s|+|t| ≤ t-s+2*|t| := by rw [abs_of_nonpos h0]; linarith [neg_abs_le t]
  simpa only [show t-s + -t = -s by ring,mul_neg,neg_mul] using hu s t rfl h₁

theorem probability_of_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℝ → Set Ω} (h : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, ω ∈ A t) :
    Tendsto (fun t => P (A t)) atTop (𝓝 1) := by
  let B (t : ℝ) := {ω | ∀ u ≥ t, ω ∈ A u}
  have hm : Monotone B := fun _ _ htu _ hw v hv => hw v (htu.trans hv)
  have ht := tendsto_measure_iUnion_atTop (μ := P) hm
  have hfull : (⋃ t, B t) =ᵐ[P] univ := by
    filter_upwards [h] with ω hw
    exact propext ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr (eventually_atTop.mp hw)⟩
  rw [measure_congr hfull,measure_univ] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun t => measure_mono fun _ hw => hw t le_rfl) (fun _ => (measure_mono (subset_univ _)).trans_eq measure_univ)

theorem forward_exit_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Ω → ℝ → ℝ → ℝ → ℝ → ℝ) (F : Ω → ℝ → EReal)
    (h : ∀ᵐ ω ∂P, ∃ C, GlobalParabolicBound (K ω) C)
    (hf : ∀ᵐ ω ∂P, IsUC (F ω) ∧ Basin (F ω) ξ)
    (ha : 0 < a) (he : 0 < ε) (s : ℝ) :
    Tendsto (fun t => P {ω | ExitWindow (K ω) (F ω) a s t ⊆ Icc ((ξ-ε)*t) ((ξ+ε)*t)})
      atTop (𝓝 1) := by
  apply probability_of_eventually
  filter_upwards [h,hf] with ω hw hu
  obtain ⟨C,hC⟩ := hw
  exact hC.forward_exit hu.1 hu.2 ha he s

end
end StationaryHorizon
