import StationaryHorizon.JumpStats

open Filter Set MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

def windowJumps (g : ℝ → PinnedPath) (r : ℝ) : Set ℝ :=
  {t | Function.leftLim (fun u => onWindow r (g u).val) t ≠ onWindow r (g t).val}

theorem leftProfile_zero {g : ℝ → PinnedPath} (hd : IsCadlag (fun t => (g t).val))
    (t : ℝ) : leftProfile g t 0 = 0 := by
  have h := leftProfile_limit hd 0 t
  rw [show (fun d => g d 0) = fun _ => (0:ℝ) from funext fun d => (g d).2] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem leftProfile_order {g : ℝ → PinnedPath} (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    (t x y : ℝ) (hxy : x ≤ y) :
    leftProfile g t y - leftProfile g t x ≤ g t y - g t x := by
  apply le_of_tendsto ((leftProfile_limit hd y t).sub (leftProfile_limit hd x t))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ho u t (le_of_lt hu) x y hxy

theorem windowJumps_eq {g : ℝ → PinnedPath} (hd : IsCadlag (fun t => (g t).val))
    (ho : ∀ s t : ℝ, s ≤ t → ∀ x y : ℝ, x ≤ y → g s y - g s x ≤ g t y - g t x)
    {r : ℝ} (hr : 0 < r) : windowJumps g r = incrementJumps g (-r) r := by
  ext t
  have he : Function.leftLim (fun u => onWindow r (g u).val) t =
      onWindow r (leftProfile g t) :=
    tendsto_nhds_unique ((cadlag_onWindow hd r).tendsto_nhdsLT_leftLim t)
      (((continuous_onWindow r).tendsto _).comp (hd.tendsto_nhdsLT_leftLim t))
  have hl := leftProfile_order hd ho t
  simp only [windowJumps, incrementJumps, mem_ofPred_eq]
  rw [he, Ne, ← endpoint_eq_onWindow (leftProfile_zero hd t) (g t).2 hl hr.le]
  exact ⟨fun hn => (hl (-r) r (by linarith)).lt_of_ne hn, fun h => h.ne⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))

include h hd in
theorem HorizonLaws.no_fixed_window_jump (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → t ∉ windowJumps (G ω) r := by
  filter_upwards [h.order hd, (h.fixed_direction hd t).1] with ω ho ht
  intro r hr
  rw [windowJumps_eq (hd ω) ho hr]
  simp [incrementJumps, leftProfile, ht]

include h hm hd

theorem HorizonLaws.expected_window_jumps {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    (∫⁻ ω, ((Ioo a b ∩ windowJumps (G ω) r).ncard : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (2 * √(2/π) * (b-a) * √(r-(-r))) := by
  rw [← h.expected_jumps hm hd (by linarith : -r < r) hab]
  apply lintegral_congr_ae
  filter_upwards [h.order hd] with ω ho
  rw [windowJumps_eq (hd ω) ho hr]

theorem HorizonLaws.all_window_jump_counts :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r →
      (∀ a b : ℝ, (Icc a b ∩ windowJumps (G ω) r).Finite) ∧
      (windowJumps (G ω) r).Countable ∧ (windowJumps (G ω) r).Infinite := by
  filter_upwards [h.order hd, h.all_jump_counts hm hd] with ω ho hc
  intro r hr
  rw [windowJumps_eq (hd ω) ho hr]
  exact hc _ _ (by linarith)

end
end StationaryHorizon
