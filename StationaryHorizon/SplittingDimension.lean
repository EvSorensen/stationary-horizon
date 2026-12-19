import StationaryHorizon.StieltjesSupport
import StationaryHorizon.JumpLower
import StationaryHorizon.JumpTails
import StationaryHorizon.SplittingVariation

open PathLaws PathLaws.Queues PathLaws.Cadlag PathLaws.DL.Draft Set MeasureTheory Filter
open scoped ENNReal

namespace StationaryHorizon

/-- Corollary 8.11, both in terms of local variation and using the
support of the actual Stieltjes measure. -/
theorem HorizonLaws.jump_dimension {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ → PinnedPath} (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, (∃ x, jumpProfile (G ω) d x ≠ 0) →
      dimH (VariationSet (jumpProfile (G ω) d)) = 1/2 ∧
      ∃ F : StieltjesFunction ℝ, (⇑F = jumpProfile (G ω) d) ∧
        dimH F.measure.support = 1/2 := by
  filter_upwards [h.order hd,h.jump_tails hm hd,h.jump_upper hm hd,h.jump_lower hm hd]
    with ω ho ht hu hl
  intro d he
  obtain ⟨hp,hn⟩ := (ht d).2 he
  have hc : Continuous (jumpProfile (G ω) d) :=
    (G ω d).val.continuous.sub (leftProfile (G ω) d).continuous
  have hd' := le_antisymm (hu d) (hl d hp hn)
  refine ⟨hd',⟨jumpProfile (G ω) d,jumpProfile_mono (hd ω) ho d,
    fun _ => hc.continuousWithinAt⟩,rfl,?_⟩
  rw [stieltjes_support]
  exact hd'

theorem HorizontalVersion.gap_eq {g : LandscapeField} {s : ℝ} {G : ℝ → PinnedPath}
    (hv : HorizontalVersion g s G) (d : ℝ) :
    directionGap g s d = jumpProfile G d := by
  funext x
  rw [directionGap,jumpProfile,(hv d x).1,(hv d x).2]

theorem gap_nonzero {g : LandscapeField} (h : RayEvent g) {d : ℝ}
    (he : Exceptional (landscapeValue g) d) (s : ℝ) : ∃ x, directionGap g s d x ≠ 0 := by
  obtain ⟨x,hx⟩ := (((h.tails d).mp he s).1.eventually (eventually_gt_atTop 0)).exists
  exact ⟨x,hx.ne'⟩

/-- Theorem 2.10(iii). The time is fixed before the probability-one
event is chosen, and all exceptional directions are covered. -/
theorem split_dimension {P : ProbabilityMeasure LandscapeField} (hp : IsDirectedLandscapeLaw P)
    (s : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ d, Exceptional (landscapeValue g) d →
      dimH {x | SplitAt g (x,s) d} = 1/2 := by
  obtain ⟨G,hm,hd,hH,hv⟩ := busemann_line hp s
  filter_upwards [ray_event hp,splitting_variation hp,hv,hH.jump_dimension hm hd]
    with g h hs hw hdim
  intro d he
  have hG := HorizontalVersion.gap_eq (G := G g) hw d
  have hv' : dimH (VariationSet (directionGap g s d)) = 1/2 := by
    rw [hG]
    exact (hdim d (by rw [← hG]; exact gap_nonzero h he s)).1
  obtain ⟨_,_,hsub,hcount,_⟩ := hs s d
  have hu := dimH_union (VariationSet (directionGap g s d))
    ({x | SplitAt g (x,s) d} \ VariationSet (directionGap g s d))
  rwa [union_sdiff_cancel hsub,hv',hcount.dimH_zero,
    max_eq_left (show (0:ℝ≥0∞) ≤ 1/2 from zero_le)] at hu

end StationaryHorizon
