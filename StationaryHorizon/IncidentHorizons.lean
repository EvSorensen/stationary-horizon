import StationaryHorizon.IndependentLines
import StationaryHorizon.HorizonReflection
import StationaryHorizon.BusemannLine
import StationaryHorizon.SlabInvariance

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

/-- At any deterministic time the past and future profiles, indexed
by increasing spatial drift, have independent horizon laws. -/
theorem incident_horizons (hp : IsDirectedLandscapeLaw P) (t : ℝ) :
    ∃ G H : LandscapeField → ℝ → PinnedPath,
      (∀ d, Measurable fun g => G g d) ∧ (∀ d, Measurable fun g => H g d) ∧
      HorizonLaws P.toMeasure G ∧ HorizonLaws P.toMeasure H ∧ IndepFun G H P.toMeasure ∧
      ∀ᵐ g ∂P.toMeasure, ∀ d : ℝ,
        futureLine g t d = (G g d : ℝ → ℝ) ∧ pastLine g t d = (H g d : ℝ → ℝ) := by
  obtain ⟨G,mg,_,lg,eg⟩ := busemann_line hp t
  obtain ⟨K,mk,_,lk,ek⟩ := busemann_line hp (-t)
  let H := fun g d => reversePath (K (flipField g) (-d))
  have hh : HorizonLaws P.toMeasure H := by
    intro n a ha
    obtain ⟨μ,hμ,hb,hl⟩ := lk.reflect n a ha
    exact ⟨μ,hμ,hb,hl.comp (flip_preserving hp).hasLaw⟩
  have eg' : ∀ᵐ g ∂P.toMeasure, ∀ d x, futureLine g t d x = G g d x :=
    eg.mono fun _ he d x => (he d x).1
  have eh' : ∀ᵐ g ∂P.toMeasure, ∀ d x, pastLine g t d x = H g d x :=
    ((flip_preserving hp).quasiMeasurePreserving.ae ek).mono fun _ he d x => (he (-d) (-x)).1
  refine ⟨G,H,mg,fun d => measurable_reversePath.comp ((mk (-d)).comp flipField.measurable),
    lg,hh,lines_independent hp t id eg' eh',?_⟩
  filter_upwards [eg',eh'] with g h₁ h₂
  exact fun d => ⟨funext (h₁ d),funext (h₂ d)⟩

end StationaryHorizon
