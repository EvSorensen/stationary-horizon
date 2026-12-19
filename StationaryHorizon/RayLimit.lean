import StationaryHorizon.FrequentMatching

open Set Filter MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

def rayProfile (u d : ℝ) (g : LandscapeField) : C(ℝ, ℝ) :=
  ⟨fun x => landscapeValue g x 0 (u*d) u - landscapeValue g 0 0 (u*d) u, by
    by_cases hu : 0 < u
    · simp_rw [landscapeValue_eq g hu]
      exact ((PathLaws.DL.continuumLandscapeSlab 0 u hu g).continuous.comp
        (continuous_id.prodMk continuous_const)).sub continuous_const
    · simp only [landscapeValue,dite_eq_right hu,sub_self]
      exact continuous_const⟩

theorem measurable_rayProfile (u d : ℝ) : Measurable (rayProfile u d) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  simp only [rayProfile,ContinuousMap.coe_mk,landscapeValue]
  split
  · exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  · exact measurable_const

def IsRayLimit (g : LandscapeField) (d : ℝ) (f : C(ℝ, ℝ)) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u in atTop, ∀ v : ℝ, |v-d| ≤ ε →
    EqOn (rayProfile u v g) f (Icc (-a) a)

variable {g : LandscapeField} {d : ℝ} {f : C(ℝ, ℝ)}

theorem IsRayLimit.tendsto (h : IsRayLimit g d f) :
    Tendsto (fun u => rayProfile u d g) atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  obtain ⟨ε,he,hu⟩ := h (|B|+1) (by positivity)
  refine (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_const_nhds (x := f) (f := (atTop : Filter ℝ))) K hk).congr ?_
  filter_upwards [hu] with u hv x hx
  exact (hv d (by simpa using he.le) (abs_le.mp
    ((show |x| ≤ B by simpa using hB x hx).trans (by linarith [le_abs_self B])))).symm

theorem ray_limit_exists (h : ∀ a : ℝ, 0 < a → ConeLimit (landscapeValue g) a d) :
    ∃ f, IsRayLimit g d f := by
  let F := fun x => limUnder atTop (fun u => rayProfile u d g x)
  have he (a : ℝ) (ha : 0 < a) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u in atTop, ∀ v : ℝ, |v-d| ≤ ε →
        EqOn (rayProfile u v g) F (Icc (-a) a) := by
    obtain ⟨ε,R,hε,_,p,hp⟩ := h a ha
    refine ⟨ε,hε,?_⟩
    filter_upwards [eventually_ge_atTop R] with u hu v hv x hx
    have ht : Tendsto (fun t => rayProfile t d g x) atTop (𝓝 (p x)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop R] with t hT
      exact (hp t hT d (by simpa using hε.le) x hx).symm
    exact (hp u hu v hv x hx).trans ht.limUnder_eq.symm
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨ε,hε,hu⟩ := he (|x|+1) (by positivity)
    obtain ⟨u,hv⟩ := hu.exists
    have hi : Icc (-(|x|+1)) (|x|+1) ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact (rayProfile u d g).continuous.continuousAt.congr
      (eventually_of_mem hi fun _ hy => hv d (by simpa using hε.le) hy)
  exact ⟨⟨F,hc⟩,he⟩

theorem measurable_ray_limit {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) (d : ℝ) :
    ∃ F : LandscapeField → C(ℝ, ℝ), Measurable F ∧
      ∀ᵐ g ∂P.toMeasure, IsRayLimit g d (F g) := by
  have he : ∀ᵐ g ∂P.toMeasure, ∃ f, IsRayLimit g d f := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ =>
      landscape_cone_limit hp (show 0 < (n:ℝ)+1 by positivity) d] with g hg
    apply ray_limit_exists
    intro a _
    obtain ⟨n,hn⟩ := exists_nat_gt a
    obtain ⟨ε,R,hε,hR,p,hp⟩ := hg n
    exact ⟨ε,R,hε,hR,p,fun u hu v hv x hx =>
      hp u hu v hv x (Icc_subset_Icc (by linarith) (by linarith) hx)⟩
  obtain ⟨F,hm,ht⟩ := measurable_limit_of_tendsto_metrizable_ae
    (μ := P.toMeasure) (L := atTop) (fun u => (measurable_rayProfile u d).aemeasurable)
    (he.mono fun _ hw => ⟨_,hw.choose_spec.tendsto⟩)
  refine ⟨F,hm,?_⟩
  filter_upwards [he,ht] with g hg hT
  obtain ⟨f,hf⟩ := hg
  rwa [tendsto_nhds_unique hT hf.tendsto]

end
end StationaryHorizon
