import StationaryHorizon.HorizonMoment
import PathLaws.Brownian.Existence.RealWindowCover
import PathLaws.KolmogorovChentsov.Metric
import PathLaws.KolmogorovChentsov.Modification

open PathLaws PathLaws.Queues MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- The continuous version supplied by Kolmogorov–Chentsov agrees
everywhere on the window with the existing continuous profile. -/
theorem HorizonLaws.window_holder (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (a : ℝ)
    {R q θ : ℝ} (hr : 0 < R) (hq : 1 < q) (ht : θ ∈ Ioo 0 ((q-1)/(2*q))) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      dist (G ω a x) (G ω a y) ≤ K * dist x y ^ θ := by
  let W := {u : (univ : Set ℝ) // |(u:ℝ)| ≤ R}
  let X := fun (u : W) (ω : Ω) => G ω a u.val.val
  have hm' (u : W) : Measurable (X u) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp (hm a))
  obtain ⟨hb,hc⟩ := real_window_coveringNumber_le univ isClosed_univ R hr
  obtain ⟨A,ha,hA⟩ := h.window_moment a hr hq
  obtain ⟨_,hk⟩ := kolmogorov_chentsov_metric (4*R) 1 (2*q) q
    (by positivity) zero_lt_one (by linarith) hq
  obtain ⟨Z,_,he,hz,_⟩ := hk W hb hc ℝ Ω P X hm' A ha
    (fun u v => hA _ _ u.property v.property)
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense W
  have : Countable D := hD.to_subtype
  filter_upwards [ae_all_iff.mpr (fun u : D => he u.val)] with ω hw
  obtain ⟨K,hK⟩ := hz ω θ ht
  have hz' : Continuous (fun u => Z u ω) :=
    (uniformContinuous_of_dist_le_mul_rpow ht.1 hK).continuous
  have hx : Continuous (fun u => X u ω) :=
    (G ω a).val.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have H : (fun u => Z u ω) = (fun u => X u ω) :=
    hDense.denseRange_val.equalizer hz' hx (funext hw)
  refine ⟨K,fun x y hx hy => ?_⟩
  let u : W := ⟨⟨x,mem_univ _⟩,hx⟩
  let v : W := ⟨⟨y,mem_univ _⟩,hy⟩
  have hkv := hK u v
  rw [show Z u ω = X u ω from congrFun H u,show Z v ω = X v ω from congrFun H v] at hkv
  exact hkv

end StationaryHorizon
