import StationaryHorizon.LandscapeSlab

open MeasureTheory ProbabilityTheory PathLaws.DL Set

namespace StationaryHorizon

noncomputable section

/-- A transformation of the landscape can be checked on one slab at a
time if it preserves composition and reindexes disjoint time intervals
by disjoint time intervals. -/
theorem landscape_transport {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure LandscapeField} (h : IsContinuumLandscapeLaw σ P)
    (F : LandscapeField ≃ᵐ LandscapeField) (a b : ℝ → ℝ → ℝ)
    (ht : ∀ s t, s < t → a s t < b s t)
    (hs : ∀ s t u v, s < t → u < v → t ≤ u ∨ v ≤ s →
      b s t ≤ a u v ∨ b u v ≤ a s t)
    (S : ∀ s t : ℝ, s < t → C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hm : ∀ s t hst, Measurable (S s t hst))
    (he : ∀ s t hst g, continuumLandscapeSlab s t hst (F g) =
      S s t hst (continuumLandscapeSlab (a s t) (b s t) (ht s t hst) g))
    (hl : ∀ s t hst,
      (σ.toMeasure.map (continuumLandscapeScaleSheet (b s t - a s t)
        (sub_pos.mpr (ht s t hst)))).map (S s t hst) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (t-s) (sub_pos.mpr hst)))
    (hc : ∀ g, MetricComposition (landscapeValue g) → MetricComposition (landscapeValue (F g))) :
    P.map F = P := by
  apply continuumLandscapeLawInterface_unique σ _ _ _ h
  refine ⟨?_,?_,?_⟩
  · intro s t hst
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_slab hst) F.measurable]
    have he' := funext (he s t hst)
    rw [show continuumLandscapeSlab s t hst ∘ F =
        S s t hst ∘ continuumLandscapeSlab (a s t) (b s t) (ht s t hst) from he',
      ← Measure.map_map (hm s t hst) (measurable_slab _),h.1]
    exact hl s t hst
  · intro k s t hst hd
    have hi := h.2.1 k (fun i => a (s i) (t i)) (fun i => b (s i) (t i))
      (fun i => ht _ _ (hst i)) (fun i j hij => hs _ _ _ _ (hst i) (hst j) (hd i j hij))
    have hi' : iIndepFun (fun i g => continuumLandscapeSlab (s i) (t i) (hst i) (F g))
        P.toMeasure := by
      simp_rw [he]
      exact hi.comp (fun i => S _ _ (hst i)) (fun i => hm _ _ (hst i))
    rw [ProbabilityMeasure.toMeasure_map,iIndepFun_iff_measure_inter_preimage_eq_mul]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi'
    intro I sets hsets
    simp only [F.map_apply,Set.preimage_iInter,← Set.preimage_comp]
    exact hi' I hsets
  · rw [ProbabilityMeasure.toMeasure_map,← F.map_ae,Filter.eventually_map]
    filter_upwards [landscape_metric h] with g hg x y s r t hsr hrt
    have h' := hc g hg x y s r t hsr hrt
    simp only [landscapeValue,dite_eq_left hsr,dite_eq_left hrt,dite_eq_left (hsr.trans hrt)] at h'
    exact ⟨fun z => h'.2 (mem_range_self z),h'.1⟩

end
end StationaryHorizon
