import StationaryHorizon.InputHalves
import StationaryHorizon.GapRepresentation
import StationaryHorizon.BrownianGap

open Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def inputDiff (p : Fin 2 → PinnedPath) : ℝ → ℝ := (p 1 : ℝ → ℝ) - (p 0 : ℝ → ℝ)

theorem quarter_diff (a ξ : ℝ) (p : Fin 2 → PinnedPath) (t : ℝ) :
    (quarterInput (a+ξ) (p 1) t - quarterInput a (p 0) t) / Real.sqrt 2 + ξ/2*t =
      inputDiff p (t/4) := by
  simp only [quarterInput, affinePath_apply, add_zero, (p 0).2, (p 1).2,
    show 1/4*t = t/4 by ring, inputDiff, Pi.sub_apply]
  field_simp
  ring

theorem future_window {x : ℝ} (hx : 0 < x) (a ξ : ℝ) (p : Fin 2 → PinnedPath) :
    maximumFuture (4*x) ξ (inputHalves a ξ p).2 = windowMax (inputDiff p) (2*x) := by
  have he (t : ℝ≥0) : (inputHalves a ξ p).2 t + ξ/2*(t:ℝ) = inputDiff p (t/4) := by
    simp only [inputHalves, pathDiff, brownianDifferencePath_apply]
    exact quarter_diff a ξ p t
  unfold maximumFuture windowMax
  congr 1
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h := NNReal.coe_le_coe.mpr ht.2
    rw [Real.coe_toNNReal _ (by positivity)] at h
    exact ⟨t/4, ⟨by positivity, by linarith⟩, (he t).symm⟩
  · rintro ⟨y,hy,rfl⟩
    let t : ℝ≥0 := ⟨4*y,mul_nonneg (by norm_num) hy.1⟩
    refine ⟨t, ⟨zero_le, NNReal.coe_le_coe.mp ?_⟩, (he t).trans ?_⟩
    · rw [Real.coe_toNNReal _ (by positivity)]
      change 4*y ≤ _
      linarith [hy.2]
    · change inputDiff p (4*y/4) = _
      ring_nf

theorem past_window (a ξ : ℝ) (p : Fin 2 → PinnedPath) :
    maximumPast ξ (inputHalves a ξ p).1 = pastMax (inputDiff p) 0 := by
  have he (t : ℝ≥0) : (inputHalves a ξ p).1 t + -ξ/2*(t:ℝ) =
      inputDiff p (-(t:ℝ)/4) := by
    rw [show -ξ/2*(t:ℝ) = ξ/2*(-(t:ℝ)) by ring]
    simp only [inputHalves, pathDiff, brownianDifferencePath_apply]
    exact quarter_diff a ξ p (-(t:ℝ))
  have hset : driftValues ξ (inputHalves a ξ p).1 = inputDiff p '' Iic 0 := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨-(t:ℝ)/4, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2)
        (by norm_num), (he t).symm⟩
    · rintro ⟨y,hy,rfl⟩
      let t : ℝ≥0 := ⟨-4*y,mul_nonneg_of_nonpos_of_nonpos (by norm_num) hy⟩
      refine ⟨t, (he t).trans ?_⟩
      change inputDiff p (-(-4*y)/4) = _
      ring_nf
  rw [maximumPast, hset, pastMax, max_eq_right]
  by_cases h : BddAbove (inputDiff p '' Iic 0)
  · apply le_csSup h
    exact ⟨0, self_mem_Iic, by simp only [inputDiff, Pi.sub_apply, (p 0).2, (p 1).2, sub_self]⟩
  · rw [Real.sSup_of_not_bddAbove h]

/-- Theorem D.5(iv), with the corrected exponent in the last term. -/
theorem HorizonLaws.gap_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {x ξ z : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (hz : 0 ≤ z) (a : ℝ) :
    P.real {ω | sSup (gapRange (G ω a) (G ω (a+ξ)) x) ≤ z} =
      correctedIncrementCDF x ξ z := by
  obtain ⟨ν, hp, hb, hq, hr⟩ := h.gap_representation hm hd hx hξ a
  let _ (i : Fin 2) := hp i
  have hl := inputHalves_law hb hq
  have hs : MeasurableSet {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) |
      max (maximumFuture (4*x) ξ p.2 - maximumPast ξ p.1) 0 ≤ z} :=
    measurableSet_le ((((measurable_maximumFuture _ _).comp measurable_snd).sub
      ((measurable_maximumPast _).comp measurable_fst)).max measurable_const) measurable_const
  rw [← brownian_gap_corrected hx hξ hz, measureReal_def, measureReal_def, hr,
    ← hl.map_eq, Measure.map_apply hl.measurable hs]
  simp only [preimage_ofPred_eq, future_window hx, past_window, inputDiff]

end
end StationaryHorizon
