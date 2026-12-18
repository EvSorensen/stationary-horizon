import StationaryHorizon.RightLimit

open Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

/-- Theorem D.5(i). The null set may depend on the prescribed direction. -/
theorem HorizonLaws.fixed_direction (h : HorizonLaws P G)
    (hc : ∀ ω, IsCadlag (fun d => (G ω d).val)) (t : ℝ) :
    (∀ᵐ ω ∂P, Function.leftLim (fun d => (G ω d).val) t = (G ω t).val) ∧
    is_two_sided_brownian_with_drift (fun ω => (G ω t).val) P 2 (2*t) := by
  constructor
  · let u (k : ℕ) : ℝ := t - 1/(k+1:ℝ)
    have hu : Tendsto u atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlt (k : ℕ) : u k < t := sub_lt_self _ (by positivity)
    have ht : Tendsto u atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, .of_forall hlt⟩
    let Y (ω : Ω) := Function.leftLim (fun d => (G ω d).val) t
    have hy (ω : Ω) : Tendsto (fun k => (G ω (u k)).val) atTop (𝓝 (Y ω)) :=
      ((hc ω).tendsto_nhdsLT_leftLim t).comp ht
    have hl := h.right_law hu (.of_forall hy)
    refine ae_eq_of_increment_le_of_map_eq P Y (fun ω => (G ω t).val)
      hl.aemeasurable_fst hl.aemeasurable_snd ?_ ?_ hl.map_eq
    · filter_upwards with ω
      have h₀ : Tendsto (fun k => G ω (u k) 0) atTop (𝓝 (Y ω 0)) :=
        ((continuous_eval_const 0).tendsto _).comp (hy ω)
      rw [show (fun k => G ω (u k) 0) = fun _ => (0:ℝ) from funext fun k => (G ω (u k)).2] at h₀
      exact ⟨tendsto_nhds_unique h₀ tendsto_const_nhds, (G ω t).2⟩
    · filter_upwards [h.order hc] with ω ho
      intro x y hxy
      have hv (z : ℝ) : Tendsto (fun k => G ω (u k) z) atTop (𝓝 (Y ω z)) :=
        ((continuous_eval_const z).tendsto _).comp (hy ω)
      exact le_of_tendsto ((hv y).sub (hv x)) (.of_forall fun k => ho _ _ (hlt k).le x y hxy)
  · obtain ⟨ν, hp, hb, hl⟩ := h.marginal t
    have hi := hl.identDistrib (MeasurePreserving.id ν).hasLaw
    exact brownian_drift_of_identDistrib hb (hi.symm.comp measurable_subtype_coe)

end StationaryHorizon
