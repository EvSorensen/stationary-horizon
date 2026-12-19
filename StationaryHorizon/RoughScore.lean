import StationaryHorizon.BrownianRough
import StationaryHorizon.UniqueMax

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.Queues MeasureTheory ProbabilityTheory Real Set

namespace StationaryHorizon

noncomputable section

def rayScore (g : LandscapeField) (p : SpaceTimePoint) (t d : ℝ) (σ : BusemannSide) (z : ℝ) :=
  landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) (0,t)

variable {P : ProbabilityMeasure LandscapeField} {p : SpaceTimePoint} {t : ℝ}

theorem fixed_rough_score (hp : IsDirectedLandscapeLaw P) (hpt : p.2 < t) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ a b : ℝ, a < b → ¬ AntitoneOn (rayScore g p t d .right) (Ioo a b) := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp t
  let K := fun (g : LandscapeField) z => landscapeValue g p.1 p.2 z t
  let A := fun (w : ℝ → ℝ) (z : ℝ) => (√2)⁻¹ * (w z + 2*d*z)
  let C := fun (w : ℝ → ℝ) (z : ℝ) => (√2)⁻¹ * (w z - 2*d*z)
  let L := A ∘ K
  let B := fun g => (√2)⁻¹ • ((G g d).val - linearDriftPath (2*d))
  have hb : IsTwoSidedBrownianReal B P.toMeasure := (hH.fixed_direction hd d).2.2
  have mk : Measurable K := by
    apply Measurable.of_eval
    intro z
    simp only [K,landscapeValue,dite_eq_left hpt]
    exact ContinuousMap.measurable_eval _
  have ma : Measurable A := Measurable.of_eval fun z =>
    measurable_const.mul ((measurable_pi_apply z).add measurable_const)
  have mc : Measurable C := Measurable.of_eval fun z =>
    measurable_const.mul ((measurable_pi_apply z).sub measurable_const)
  have ml : Measurable L := ma.comp mk
  have mb : Measurable (fun g z => B g z) :=
    mc.comp (Measurable.of_eval fun z => (ContinuousMap.measurable_eval z).comp
      (measurable_subtype_coe.comp (hm d)))
  have hi : IndepFun L (fun g x => B g x) P.toMeasure := by
    have hc := busemann_independent hp t (fun z => continuumMetricPoint p.1 z p.2 t hpt)
      (fun _ : ℝ => d) (fun _ => .right) (fun x => (x,t)) (fun _ => (0,t))
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    refine (hc.comp ma mc).congr ?_ ?_
    · exact .of_forall fun g => congrArg A (funext fun z => (landscapeValue_eq g hpt p.1 z).symm)
    · filter_upwards [he] with g hv
      exact congrArg C (funext fun z => (hv d z).1)
  let F := fun g z => L g z + B g z
  have hf (g) : Continuous (F g) := by
    have hk : Continuous (K g) :=
      (landscape_slice_continuous g p.2).comp_continuous
        (show Continuous (fun z : ℝ => ((t,z),p.1)) by fun_prop) (fun _ => hpt)
    have hl : Continuous (L g) := by
      change Continuous (fun z => (√2)⁻¹ * (K g z + 2*d*z))
      fun_prop
    exact hl.add (B g).continuous
  have mf (z) : Measurable (fun g => F g z) :=
    ((measurable_pi_apply z).comp ml).add ((measurable_pi_apply z).comp mb)
  filter_upwards [he,rough_intervals hf mf (independent_brownian_rough hb ml mb hi)] with g hv hr
  have eq (z : ℝ) : F g z = (√2)⁻¹ * rayScore g p t d .right z := by
    unfold rayScore
    rw [(hv d z).1]
    change (√2)⁻¹ * (K g z + 2*d*z) + (√2)⁻¹ * (G g d z - 2*d*z) =
      (√2)⁻¹ * (K g z + G g d z)
    ring
  intro a b hab ha
  apply hr a b hab
  intro x hx y hy hxy
  rw [eq,eq]
  exact mul_le_mul_of_nonneg_left (ha hx hy hxy) (by positivity)

end
end StationaryHorizon
