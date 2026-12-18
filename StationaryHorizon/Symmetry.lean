import StationaryHorizon.FamilyOrder
import StationaryHorizon.SheetCadlag

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → ℝ → PinnedPath}

theorem cadlag_reindex {f : ℝ → C(ℝ, ℝ)} (hf : IsCadlag f) {u : ℝ → ℝ}
    (hu : Continuous u) (hs : StrictMono u) : IsCadlag (fun t => f (u t)) := by
  constructor
  · intro t
    apply (hf.isRightContinuous (u t)).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hu.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hs hy
  · intro t
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (u t)
    refine ⟨l, hl.comp ?_⟩
    refine tendsto_nhdsWithin_iff.mpr ⟨(hu.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hs hy

set_option maxHeartbeats 850000 in
/-- Joint form of Theorem D.5(ii,iii). Affine reindexing, spatial translation
and recentering, height scaling and a drift correction preserve the path law. -/
theorem HorizonLaws.symmetry (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hscale : c^2*r = 1)
    (b d : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (hs : StrictMono u)
    (hdrift : ∀ t, c*r*(2*u t)+d = 2*t) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun t => (G ω t).val, hd ω⟩) P P ∧
      ∀ ω t x, (Y ω).val t x = c * (G ω (u t) (r*x+b) - G ω (u t) b) + d*x := by
  let T : C(ℝ, ℝ) → C(ℝ, ℝ) := fun p => ⟨fun x => c * (p (r*x+b) - p b) + d*x,
    (continuous_const.mul ((p.continuous.comp ((continuous_const.mul continuous_id).add
      continuous_const)).sub continuous_const)).add (continuous_const.mul continuous_id)⟩
  have ht : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_const.mul ((continuous_eval.comp
      (continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const))).sub
        ((continuous_eval_const b).comp continuous_fst))).add (continuous_const.mul continuous_snd)
  let Y (ω : Ω) : CadlagPath C(ℝ, ℝ) :=
    ⟨fun t => T (G ω (u t)).val, (cadlag_reindex (hd ω) hu hs).continuous_comp ht⟩
  have hy : Measurable Y := (measurable_iff_eval _).mpr fun t =>
    ht.measurable.comp (measurable_subtype_coe.comp (hm (u t)))
  have hG : Measurable (fun ω => (⟨fun t => (G ω t).val, hd ω⟩ : CadlagPath C(ℝ, ℝ))) :=
    (measurable_iff_eval _).mpr fun t => measurable_subtype_coe.comp (hm t)
  refine ⟨Y, hy, cadlag_law hy hG ?_, fun _ _ _ => rfl⟩
  intro n a ha
  obtain ⟨μ, hμ, hb, hi⟩ := h n (u ∘ a) (hs.comp ha)
  obtain ⟨ν, hν, hb', hi'⟩ := h n a ha
  let _ (i : Fin n) : IsProbabilityMeasure (μ i) := hμ i
  let _ (i : Fin n) : IsProbabilityMeasure (ν i) := hν i
  have ha' : StrictMono (fun i => 2 * (u ∘ a) i) :=
    fun _ _ he => mul_lt_mul_of_pos_left ((hs.comp ha) he) two_pos
  have hp := profile_scaling hr hc b d ha' hb (ν := ν) (fun i => by
    rw [hscale, one_mul, Function.comp_apply, hdrift]
    exact hb' i)
  exact ((hp.hasLaw.comp hi).identDistrib hi').comp
    (Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i))

/-- Theorem D.5(ii), including the common shift of the direction index. -/
theorem HorizonLaws.scaling (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))
    {c : ℝ} (hc : 0 < c) (ν : ℝ) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun t => (G ω t).val, hd ω⟩) P P ∧
      ∀ ω t x, (Y ω).val t x = c * G ω (c*(t+ν)) ((c^2)⁻¹*x) - 2*ν*x := by
  have hmono : StrictMono (fun t => c*(t+ν)) :=
    fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_left h _) hc
  have hscale : c^2 * (c^2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨Y, hy, hl, he⟩ := h.symmetry (u := fun t => c*(t+ν))
    hm hd (by positivity) hc hscale 0 (-(2*ν))
    (continuous_const.mul (continuous_id.add continuous_const)) hmono
    (fun t => by field_simp; ring)
  refine ⟨Y, hy, hl, fun ω t x => ?_⟩
  rw [he, add_zero, (G ω _).2, sub_zero, neg_mul, sub_eq_add_neg]

/-- Theorem D.5(iii), spatial stationarity of the whole family. -/
theorem HorizonLaws.spatial_stationarity (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val)) (y : ℝ) :
    ∃ Y : Ω → CadlagPath C(ℝ, ℝ), Measurable Y ∧
      IdentDistrib Y (fun ω => ⟨fun t => (G ω t).val, hd ω⟩) P P ∧
      ∀ ω t x, (Y ω).val t x = G ω t (x+y) - G ω t y := by
  obtain ⟨Y, hy, hl, he⟩ := h.symmetry hm hd one_pos one_pos (by norm_num) y 0
    continuous_id strictMono_id (by simp)
  refine ⟨Y, hy, hl, fun ω t x => ?_⟩
  simpa using he ω t x

end StationaryHorizon
