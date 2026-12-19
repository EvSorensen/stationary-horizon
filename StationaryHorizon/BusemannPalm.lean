import StationaryHorizon.LevyIdentity
import StationaryHorizon.PairPalm
import StationaryHorizon.SplittingDimension

open PathLaws PathLaws.DL.Draft PathLaws.Queues MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace StationaryHorizon

/-- A version of the Palm identity for the Busemann difference at time s.
The separation coordinates are the first positive times of f and −f(−·).
Both paths restart at their own separation coordinates. -/
def BusemannPairVersion (g : LandscapeField) (s : ℝ) (G : ℝ → PinnedPath) : Prop :=
  HorizontalVersion g s G ∧ ∀ d : ℝ,
    (∀ x : ℝ≥0, forwardJump G d x = directionGap g s d x ∧
      backwardJump G d x = -directionGap g s d (-(x:ℝ))) ∧
    (Exceptional (landscapeValue g) d ↔ (PositiveTimes (forwardJump G d)).Nonempty) ∧
    (Exceptional (landscapeValue g) d ↔ (PositiveTimes (backwardJump G d)).Nonempty)

/-- Theorem 8.1. For each fixed time, in particular time zero, a version
of the Palm kernel is the constant product law. Every version agrees
with this one almost everywhere. -/
theorem busemann_palm {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (s : ℝ) :
    NormalizedLocalTimeLaw (restartLaw 0) ∧
    ∃ G : LandscapeField → ℝ → PinnedPath,
      (∀ᵐ g ∂P.toMeasure, BusemannPairVersion g s (G g)) ∧
      IsPairPalm P.toMeasure G (Kernel.const _ independentRecords) ∧
      ∀ (Q : Kernel (ℝ × ℝ) WienerPair), IsMarkovKernel Q → IsPairPalm P.toMeasure G Q →
        ∀ᵐ p ∂positivePlane, Q p = (restartLaw 0).prod (restartLaw 0) := by
  obtain ⟨G,hm,hd,h,hv⟩ := busemann_line hp s
  refine ⟨levy_record_law,G,?_,h.pair_constant_palm hm hd,fun Q hQ hq =>
    h.pair_palm_unique hm hd hq⟩
  filter_upwards [hv,ray_event hp,h.jump_tails hm hd] with g hw hr ht
  refine ⟨hw,fun d => ?_⟩
  have he := HorizontalVersion.gap_eq (G := G g) hw d
  have hi : Exceptional (landscapeValue g) d ↔ ∃ x, jumpProfile (G g) d x ≠ 0 := by
    rw [← he]
    refine ⟨fun h => gap_nonzero hr h s,?_⟩
    rintro ⟨x,hx⟩
    exact ⟨(x,s),(0,s),(sub_ne_zero.mp hx).symm⟩
  refine ⟨fun x => ?_,hi.trans (ht d).1.symm,hi.trans ⟨fun hx =>
    backward_nonempty ((ht d).2 hx).2,?_⟩⟩
  · rw [he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨u,_,hu⟩
    change 0 < -jumpProfile (G g) d (-(u:ℝ)) at hu
    exact ⟨-(u:ℝ),(neg_pos.mp hu).ne⟩

end StationaryHorizon
