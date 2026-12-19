import StationaryHorizon.Matching
import StationaryHorizon.Construction
import StationaryHorizon.Frequent
import StationaryHorizon.SlabInvariance

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath}

/-- For a fixed direction and spatial window, some positive angular
width gives exactly equal endpoint increments at unbounded times. -/
theorem frequent_matching (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun L G Q) {a : ℝ} (hw : 0 < a) (d : ℝ) :
    ∀ᵐ ω ∂Q, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ T in atTop, MatchingSlab (landscapeValue (L ω)) a d ε T := by
  let T (i : ℕ) := (i:ℝ)+1
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hf := (flip_preserving hp).hasLaw.comp hl
  choose Y hY hdist hey using fun i => slab_invariance hp hf (flipField.measurable.comp hm)
    hg hd ha (hi.comp flipField.measurable measurable_id)
      (show -T i < 0 by unfold T; exact neg_lt_zero.mpr (by positivity))
  let D := fun _ : Fin 1 => -d
  have hfreq := frequent_stationary_test hY hdist (measurableSet_sameEndpoints D a)
    (ha.eventual_endpoints hg hd D hw)
  have h₁ := ae_all_iff.mpr (fun n : ℕ => ha.comparison_profile hd (-d-directionRadius n))
  have h₂ := ae_all_iff.mpr (fun n : ℕ => ha.comparison_profile hd (-d+directionRadius n))
  filter_upwards [regular_of_law hp hf,ae_all_iff.mpr hey,hfreq,h₁,h₂] with ω hr hy hω hl' hu'
  obtain ⟨n,hn⟩ := hω
  have he := directionRadius_pos n
  have hmatch := eventual_matching (G := L ω) hr hw he (hl' n).1 (hl' n).2 (hu' n).1 (hu' n).2
  refine ⟨directionRadius n/2,half_pos he,frequently_atTop.mpr fun r => ?_⟩
  obtain ⟨i,hs,hi',hm'⟩ := (hn.and_eventually
    ((ht.eventually (eventually_ge_atTop r)).and (ht.eventually hmatch))).exists
  refine ⟨T i,hi',hm' ?_⟩
  have eq := hs 0
  simp only [D,hy i,Function.comp_apply] at eq
  linarith only [eq]

/-- Fixed deterministic direction, with simultaneous stabilization
throughout a random open cone of destinations. The event is intrinsic
to the original landscape, with the independent horizon integrated out. -/
theorem landscape_cone_limit (hp : IsDirectedLandscapeLaw P) {a : ℝ} (hw : 0 < a) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ConeLimit (landscapeValue g) a d := by
  obtain ⟨μ,H,hμ,hm,hd,ha⟩ := cadlag_horizon_exists
  let R := P.toMeasure.prod μ
  have h₁ : HasLaw Prod.fst P.toMeasure R := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd μ R := measurePreserving_snd.hasLaw
  have hH : HorizonLaws R (H ∘ Prod.snd) := by
    intro k v hv
    obtain ⟨ν,hν,hb,hl⟩ := ha k v hv
    exact ⟨ν,hν,hb,hl.comp h₂⟩
  have hi : IndepFun Prod.fst (H ∘ Prod.snd) R := indepFun_prod measurable_id (Measurable.of_eval hm)
  have hf := frequent_matching hp h₁ measurable_fst (fun t => (hm t).comp measurable_snd)
    (fun ω => hd ω.2) hH hi hw d
  filter_upwards [landscape_regular hp,Measure.ae_ae_of_ae_prod hf] with g hr hf'
  obtain ⟨_,ε,he,hf''⟩ := hf'.exists
  obtain ⟨_,hc⟩ := hr.bound
  exact hc.cone_limit hr.metric hr.ordered hw he hf''

end
end StationaryHorizon
