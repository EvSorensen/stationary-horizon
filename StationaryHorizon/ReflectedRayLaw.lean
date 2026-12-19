import StationaryHorizon.RayAttraction
import StationaryHorizon.SpaceReflection

open Set Filter MeasureTheory ProbabilityTheory PathLaws PathLaws.DL.Draft
open PathLaws.Queues PathLaws.Cadlag
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : ProbabilityMeasure LandscapeField} {L : Ω → LandscapeField}
    {G : Ω → ℝ → PinnedPath} {k : ℕ} {F : Ω → Fin k → C(ℝ, ℝ)}

/-- The reflected spatial limits, indexed by the opposite directions,
have the horizon law. -/
theorem reflected_ray_law (hp : IsDirectedLandscapeLaw P)
    (hl : HasLaw L P.toMeasure Q) (hm : Measurable L)
    (hg : ∀ d, Measurable (fun ω => G ω d))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ha : HorizonLaws Q G) (hi : IndepFun L G Q)
    (d : Fin k → ℝ) (hmf : Measurable F)
    (he : ∀ᵐ ω ∂Q, ∀ i, IsRayLimit (L ω) (d i) (F ω i)) :
    IdentDistrib (fun ω i => reverseSpace (F ω i)) (fun ω i => (G ω (-(d i))).val) Q Q := by
  classical
  have hf := (flip_preserving hp).hasLaw.comp hl
  have hs (T : ℝ) (ht : 0 < T) := slab_invariance hp hf (flipField.measurable.comp hm)
    hg hd ha (hi.comp flipField.measurable measurable_id) (neg_lt_zero.mpr ht)
  let E := fun w : DirectionPath => fun i => w.val (-(d i))
  have hE : Measurable E := Measurable.of_eval fun i => measurable_eval (-(d i))
  let Y := fun T => if h : 0 < T then E ∘ (hs T h).choose else fun ω i => (G ω (-(d i))).val
  have hy : ∀ᶠ T in atTop, IdentDistrib (Y T) (fun ω i => (G ω (-(d i))).val) Q Q := by
    filter_upwards [eventually_gt_atTop 0] with T ht
    simp only [Y,dite_eq_left ht]
    exact (hs T ht).choose_spec.2.1.comp hE
  let X := fun ω i => reverseSpace (F ω i)
  have hx : Measurable X :=
    Measurable.of_eval fun i => measurable_reverseSpace.comp ((measurable_pi_apply i).comp hmf)
  refine invariant_path_law (X := fun _ => X) (weak_limit_of_local_agreement
    (fun _ => hx.aemeasurable) hy ?_) (fun _ _ => IdentDistrib.refl hx.aemeasurable)
  intro a hw
  have hb := ae_all_iff.mpr fun i => ha.comparison_profile hd (-(d i))
  let B := fun T : ℝ => {ω | ∀ i, ∀ x ∈ Icc (-a) a,
    evolve (landscapeValue (flipField (L ω))) (extendedPath (G ω (-(d i)))) (-T) 0 x -
      evolve (landscapeValue (flipField (L ω))) (extendedPath (G ω (-(d i)))) (-T) 0 0 =
        F ω i (-x)}
  have hl' : Tendsto (fun T => Q (B T)) atTop (𝓝 1) := by
    apply probability_of_eventually
    filter_upwards [regular_of_law hp hf,he,hb] with ω hr hu hv
    exact eventually_all.mpr fun i => (hu i).attraction hr (hv i).1 (hv i).2 hw
  apply hl'.congr'
  filter_upwards [eventually_gt_atTop 0] with T ht
  apply measure_congr
  filter_upwards [(hs T ht).choose_spec.2.2] with ω hω
  simp only [Y,dite_eq_left ht,Function.comp_apply,E,hω,B,mem_ofPred_eq,X]
  exact propext (forall_congr' fun i => forall_congr' fun x => forall_congr' fun _ => eq_comm)

end
end StationaryHorizon
