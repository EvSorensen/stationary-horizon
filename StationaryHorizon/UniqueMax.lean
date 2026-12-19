import StationaryHorizon.UniqueBrownianMax
import StationaryHorizon.FutureBusemann
import StationaryHorizon.BusemannLine
import StationaryHorizon.ExtremeRay

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.Queues MeasureTheory ProbabilityTheory Real

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField} {p : SpaceTimePoint} {t : ℝ}

/-- At prescribed endpoints in time, a fixed start and a deterministic
direction have a unique signed maximizer almost surely. -/
theorem fixed_unique_max (hp : IsDirectedLandscapeLaw P) (hpt : p.2 < t) (d : ℝ) :
    ∀ᵐ g ∂P.toMeasure, (signedMaxes g d .right p t).Subsingleton := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp t
  let L := fun (g : LandscapeField) z => landscapeValue g p.1 p.2 z t
  let B := fun g => (√2)⁻¹ • ((G g d).val - linearDriftPath (2*d))
  let A := fun (w : ℝ → ℝ) (z : ℝ) => (√2)⁻¹ * (w z - 2*d*z)
  have hb : IsTwoSidedBrownianReal B P.toMeasure := (hH.fixed_direction hd d).2.2
  have ml : Measurable L := by
    apply Measurable.of_eval
    intro z
    simp only [L,landscapeValue,dite_eq_left hpt]
    exact ContinuousMap.measurable_eval _
  have ma : Measurable A := Measurable.of_eval fun z =>
    measurable_const.mul ((measurable_pi_apply z).sub measurable_const)
  have mb : Measurable (fun g z => B g z) :=
    ma.comp (Measurable.of_eval fun x => (ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp (hm d)))
  have hi : IndepFun L (fun g x => B g x) P.toMeasure := by
    have hc := busemann_independent hp t (fun z => continuumMetricPoint p.1 z p.2 t hpt)
      (fun _ : ℝ => d) (fun _ => .right) (fun x => (x,t)) (fun _ => (0,t))
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    refine (hc.comp measurable_id ma).congr ?_ ?_
    · exact .of_forall fun g => funext fun z => (landscapeValue_eq g hpt p.1 z).symm
    · filter_upwards [he] with g hv
      exact funext fun z => congrArg (fun u => (√2)⁻¹ * (u - 2*d*z)) (hv d z).1
  filter_upwards [busemann_event hp,he,unique_brownian_max hb ml mb hi (2*d)]
    with g h hv hu
  have hl : Continuous (L g) :=
    (landscape_slice_continuous g p.2).comp_continuous
      (show Continuous (fun z : ℝ => ((t,z),p.1)) by fun_prop) (fun _ => hpt)
  have hw : Continuous (fun z => busemann (landscapeValue g) d .right (z,t) (0,t)) := by
    simpa only [Function.comp_def] using (h.continuous d .right).comp
      (show Continuous (fun z : ℝ => ((z,t),(0,t))) by fun_prop)
  apply hu (fun z => L g z + busemann (landscapeValue g) d .right (z,t) (0,t)) (hl.add hw)
  intro z
  rw [(hv d z).1]
  change L g z + G g d z = L g z + √2*((√2)⁻¹ * (G g d z - 2*d*z)) + 2*d*z
  rw [mul_inv_cancel_left₀ (by positivity : √2 ≠ 0)]
  ring

end StationaryHorizon
