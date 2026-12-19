import StationaryHorizon.CappedGrid
import StationaryHorizon.HorizonChanges
import StationaryHorizon.Symmetry

open Filter Set MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Real
open scoped Topology ENNReal

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {M a b x y : ℝ}

def jumpCost (G : Ω → ℝ → PinnedPath) (M a b x y : ℝ) (ω : Ω) : ℝ≥0∞ :=
  cappedMass M (directionIncrement G x y ω) a b

theorem measurable_jumpCost (hm : ∀ t, Measurable (fun ω => G ω t)) (M a b x y : ℝ) :
    Measurable (jumpCost G M a b x y) :=
  measurable_cappedMass (measurable_directionIncrement hm x y) M a b

variable (h : HorizonLaws P G) (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun t => (G ω t).val))

include h hm hd

theorem HorizonLaws.jumpCost_shift (M a b x y : ℝ) :
    (∫⁻ ω, jumpCost G M a b x y ω ∂P) = ∫⁻ ω, jumpCost G M a b 0 (y-x) ω ∂P := by
  obtain ⟨Y,_,hl,he⟩ := h.spatial_stationarity hm hd x
  let F (p : CadlagPath C(ℝ, ℝ)) (d : ℝ) := p.val d (y-x) - p.val d 0
  have hf (d : ℝ) : Measurable (fun p => F p d) :=
    ((ContinuousMap.measurable_eval _).comp (measurable_eval d)).sub
      ((ContinuousMap.measurable_eval _).comp (measurable_eval d))
  have eq (ω : Ω) : F (Y ω) = directionIncrement G x y ω := by
    funext d
    simp [F,he,directionIncrement]
  have hi := (hl.comp (measurable_cappedMass hf M a b)).lintegral_eq
  simp only [Function.comp_apply,eq] at hi
  exact hi

theorem HorizonLaws.jumpCost_bound (hM : 0 ≤ M) (hab : a < b) (hxy : x ≤ y) :
    (∫⁻ ω, jumpCost G M a b x y ω ∂P) ≤
      ENNReal.ofReal (M*((b-a)*(2*√(2/π)))*√(y-x)) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · have hz (ω : Ω) (n : ℕ) (u v : ℝ) : cappedGrid M (directionIncrement G x x ω) n u v = 0 := by
      induction n generalizing u v with
      | zero => simp [cappedGrid,directionIncrement,hM]
      | succ n ih => simp [cappedGrid,ih]
    simp [jumpCost,cappedMass,hz]
  refine (lintegral_mono (fun ω => cappedMass_bound hM (directionIncrement G x y ω) a b)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.expected_changes hm hd hlt hab,
    ← ENNReal.ofReal_mul hM, show 2*(y-x)/π = 2/π*(y-x) by ring, Real.sqrt_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end
end StationaryHorizon
