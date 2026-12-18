import StationaryHorizon.Gap
import StationaryHorizon.Symmetry

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

def windowMax (u : ℝ → ℝ) (d : ℝ) := sSup (u '' Icc 0 d)

theorem pastMax_split {u : ℝ → ℝ} (hc : Continuous u) (ht : Tendsto u atBot atBot)
    {d : ℝ} (hd : 0 ≤ d) :
    pastMax u d - pastMax u 0 = max (windowMax u d - pastMax u 0) 0 := by
  have he : pastMax u d = max (windowMax u d) (pastMax u 0) := by
    refine le_antisymm (csSup_le (nonempty_Iic.image u) ?_) (max_le ?_ (pastMax_mono hc ht hd))
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total 0 x with h | h
      · exact (le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn)
          ⟨x, ⟨h,hx⟩, rfl⟩).trans (le_max_left _ _)
      · exact (le_csSup (past_bdd hc ht 0) ⟨x,h,rfl⟩).trans (le_max_right _ _)
    · exact csSup_le_csSup (past_bdd hc ht d) ((nonempty_Icc.mpr hd).image u)
        (image_mono Icc_subset_Iic_self)
  rw [he, ← max_sub_sub_right, sub_self]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.window_shift (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (a z : ℝ) :
    P {ω | sSup (gapRange (G ω a) (G ω (a+ξ)) x) ≤ z} =
      P {ω | G ω (a+ξ) (2*x) - G ω a (2*x) ≤ z} := by
  rw [h.gap_event hx hξ a z]
  obtain ⟨Y, _, hl, hy⟩ := h.spatial_stationarity hm hd (-x)
  have he (t : ℝ) : Measurable (fun p : CadlagPath C(ℝ, ℝ) => p.val t (2*x)) :=
    (ContinuousMap.measurable_eval _).comp (measurable_eval t)
  have hr := (hl.comp ((he (a+ξ)).sub (he a))).measure_mem_eq (measurableSet_Iic (a := z))
  change P {ω | (Y ω).val (a+ξ) (2*x) - (Y ω).val a (2*x) ≤ z} =
    P {ω | G ω (a+ξ) (2*x) - G ω a (2*x) ≤ z} at hr
  simpa only [hy, show 2*x + -x = x by ring] using hr

/-- The law used in the convolution comes from the maximum on a finite
interval and the past maximum of the difference of independent inputs. -/
theorem HorizonLaws.gap_representation (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t)) (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (a : ℝ) :
    ∃ ν : Fin 2 → Measure PinnedPath, (∀ i, IsProbabilityMeasure (ν i)) ∧
      is_two_sided_brownian_with_drift Subtype.val (ν 0) 2 (2*a) ∧
      is_two_sided_brownian_with_drift Subtype.val (ν 1) 2 (2*(a+ξ)) ∧
      ∀ z, P {ω | sSup (gapRange (G ω a) (G ω (a+ξ)) x) ≤ z} =
        Measure.pi ν {p | let u := (p 1 : ℝ → ℝ) - (p 0 : ℝ → ℝ); max (windowMax u (2*x) - pastMax u 0) 0 ≤ z} := by
  let b : Fin 2 → ℝ := ![a,a+ξ]
  have hb : StrictMono b := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    rw [hi, hj]
    exact lt_add_of_pos_right _ hξ
  obtain ⟨ν, hp, hw, hl⟩ := h 2 b hb
  let _ (i : Fin 2) := hp i
  refine ⟨ν, hp, hw 0, hw 1, fun z => ?_⟩
  rw [h.window_shift hm hd hx hξ]
  have he (i : Fin 2) : Measurable (fun p : Fin 2 → PinnedPath => p i (2*x)) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hs : MeasurableSet {p : Fin 2 → PinnedPath | p 1 (2*x) - p 0 (2*x) ≤ z} :=
    measurableSet_le ((he 1).sub (he 0)) measurable_const
  change P ((fun ω i => G ω (b i)) ⁻¹' {p : Fin 2 → PinnedPath | p 1 (2*x) - p 0 (2*x) ≤ z}) = _
  rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable hs, hl.map_eq, profileLaw,
    Measure.map_apply (measurable_horizon _) hs]
  apply measure_congr
  have hslope (i : Fin 2) := (measurePreserving_eval ν i).quasiMeasurePreserving.ae
    (brownian_slope (hw i))
  filter_upwards [hslope 0, hslope 1] with p hp₀ hp₁
  have hq := (queue_slopes hp₀ hp₁ (mul_lt_mul_of_pos_left (hb (show 0 < (1:Fin 2) by decide))
    two_pos)).1
  let u := (p 1 : ℝ → ℝ) - (p 0 : ℝ → ℝ)
  have hc : Continuous u := (p 1).1.continuous.sub (p 0).1.continuous
  apply propext
  change (queue (p 0,p 1)).2 (2*x) - p 0 (2*x) ≤ z ↔
    max (windowMax u (2*x) - pastMax u 0) 0 ≤ z
  rw [queue_phi hq, ← pastMax_split hc (queue_tail hq) (by positivity : 0 ≤ 2*x)]
  unfold u
  ring_nf

end
end StationaryHorizon
