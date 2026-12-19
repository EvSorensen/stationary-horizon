import StationaryHorizon.HorizonReflection
import StationaryHorizon.ReflectedRayLaw

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField}

theorem IsRayLimit.zero {g : LandscapeField} {d : ℝ} {f : C(ℝ, ℝ)}
    (h : IsRayLimit g d f) : f 0 = 0 := by
  obtain ⟨ε,hε,hu⟩ := h 1 one_pos
  obtain ⟨u,hv⟩ := hu.exists
  exact (hv d (by simpa using hε.le) (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)).symm.trans
    (sub_self _)

theorem ray_horizon_laws (hp : IsDirectedLandscapeLaw P)
    {F : LandscapeField → ℝ → PinnedPath} (hmf : ∀ d, Measurable (fun g => F g d))
    (he : ∀ d, ∀ᵐ g ∂P.toMeasure, IsRayLimit g d (F g d).val) :
    HorizonLaws P.toMeasure F := by
  obtain ⟨μ,H,hμ,hm,hd,ha⟩ := cadlag_horizon_exists
  let R := P.toMeasure.prod μ
  have h₁ : HasLaw Prod.fst P.toMeasure R := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd μ R := measurePreserving_snd.hasLaw
  have hH : HorizonLaws R (H ∘ Prod.snd) := by
    intro k v hv
    obtain ⟨ν,hν,hb,hl⟩ := ha k v hv
    exact ⟨ν,hν,hb,hl.comp h₂⟩
  have hi : IndepFun Prod.fst (H ∘ Prod.snd) R := indepFun_prod measurable_id (Measurable.of_eval hm)
  intro k a h
  obtain ⟨ν,hν,hb,hl⟩ := hH.reflect k a h
  let X := fun g i => F g (a i)
  have hX : Measurable X := Measurable.of_eval fun i => hmf (a i)
  have hf : Measurable (fun w : LandscapeField × (ℝ → PinnedPath) => fun i => (X w.1 i).val) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp ((hmf (a i)).comp measurable_fst)
  have hr := reflected_ray_law hp h₁ measurable_fst (fun t => (hm t).comp measurable_snd)
    (fun ω => hd ω.2) hH hi a hf
    (measurePreserving_fst.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i => he (a i)))
  let A := fun p : Fin k → C(ℝ, ℝ) => fun i => pinPath (reverseSpace (p i))
  have hA : Measurable A := Measurable.of_eval fun i =>
    measurable_pinPath.comp (measurable_reverseSpace.comp (measurable_pi_apply i))
  have h' := (hr.comp hA).map_eq
  simp only [Function.comp_def,A,pin_reverse_twice,pin_reverse] at h'
  refine ⟨ν,hν,hb,hX.aemeasurable,?_⟩
  change P.toMeasure.map X = _
  rw [← h₁.map_eq,Measure.map_map hX measurable_fst]
  exact h'.trans hl.map_eq

/-- The limiting direction process on the time-zero line has a
measurable càdlàg modification with the full stationary horizon law. -/
theorem ray_horizon (hp : IsDirectedLandscapeLaw P) :
    ∃ G : LandscapeField → ℝ → PinnedPath,
      (∀ d, Measurable (fun g => G g d)) ∧
      (∀ g, IsCadlag (fun d => (G g d).val)) ∧ HorizonLaws P.toMeasure G ∧
      ∀ d, ∀ᵐ g ∂P.toMeasure, IsRayLimit g d (G g d).val := by
  choose f hm he using measurable_ray_limit hp
  let F := fun g d => pinPath (f d g)
  have hF (d : ℝ) : Measurable (fun g => F g d) := measurable_pinPath.comp (hm d)
  have hf (d : ℝ) : ∀ᵐ g ∂P.toMeasure, IsRayLimit g d (F g d).val := by
    filter_upwards [he d] with g hg
    unfold F
    rwa [pinPath_eq hg.zero]
  obtain ⟨Y,hy,hY⟩ := (ray_horizon_laws hp hF hf).cadlag_modification hF
  let G := fun g d => pinPath ((Y g).val d)
  have hG (d : ℝ) : Measurable (fun g => G g d) :=
    measurable_pinPath.comp ((measurable_eval d).comp hy)
  have hg (d : ℝ) : ∀ᵐ g ∂P.toMeasure, IsRayLimit g d (G g d).val := by
    filter_upwards [hf d,hY d] with g hw hEq
    change (F g d).val = (Y g).val d at hEq
    unfold G
    rwa [← hEq,pinPath_eq (F g d).property]
  refine ⟨G,hG,?_,ray_horizon_laws hp hG hg,hg⟩
  have hc : Continuous (fun p : C(ℝ, ℝ) => (pinPath p).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.sub ((continuous_eval_const 0).comp continuous_fst)
  exact fun g => (Y g).property.continuous_comp hc

end
end StationaryHorizon
