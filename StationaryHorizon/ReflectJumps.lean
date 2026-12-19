import StationaryHorizon.ShiftJumps

open PathLaws PathLaws.Cadlag PathLaws.Queues MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Spatial reflection interchanges the two sides of every jump.
The reflected process is given its right-continuous version. -/
theorem HorizonLaws.reflect_jumps (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∃ H : Ω → ℝ → PinnedPath, HorizonLaws P H ∧ (∀ d, Measurable (fun ω => H ω d)) ∧
      (∀ ω, IsCadlag (fun d => (H ω d).val)) ∧ ∀ᵐ ω ∂P, ∀ d x,
        jumpProfile (H ω) d x = -jumpProfile (G ω) (-d) (-x) := by
  obtain ⟨Y,hy,hl,he⟩ := h.reflection hm hd
  let H := pinCadlag ∘ Y
  refine ⟨H,h.pin_law hd hl,fun d => measurable_pinPath.comp ((measurable_eval d).comp hy),
    fun ω => pinCadlag_reg (Y ω),?_⟩
  filter_upwards [he,ae_all_iff.mpr (fun q : ℚ => (h.fixed_direction hd (q:ℝ)).1)]
    with ω hv hf
  intro d x
  have hr (u : ℝ) : H ω u x = leftProfile (G ω) (-u) (-x) := by
    change (Y ω).val u x - (Y ω).val u 0 = _
    rw [hv,hv,neg_zero,leftProfile_zero (hd ω),sub_zero]
  obtain ⟨u,_,hu,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) (-d)
  have ha : Tendsto (fun k => (u k : ℝ)) atTop (𝓝[>] (-d)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hu⟩
  have hb : Tendsto (fun k => -(u k : ℝ)) atTop (𝓝[<] d) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.neg,
      .of_forall fun k => mem_Iio.mpr (by linarith only [show -d < (u k : ℝ) from hu k])⟩
  have hu' : Tendsto (fun k => G ω (u k) (-x)) atTop (𝓝 (G ω (-d) (-x))) :=
    ((continuous_eval_const (-x)).tendsto _).comp (((hd ω).isRightContinuous (-d)).tendsto.comp ha)
  have hh : leftProfile (H ω) d x = G ω (-d) (-x) := by
    apply tendsto_nhds_unique ((leftProfile_limit (pinCadlag_reg (Y ω)) x d).comp hb)
    refine hu'.congr fun k => ?_
    change G ω (u k) (-x) = H ω (-(u k:ℝ)) x
    rw [hr,neg_neg,leftProfile,hf]
  unfold jumpProfile
  rw [hr,hh,neg_sub]

end StationaryHorizon
