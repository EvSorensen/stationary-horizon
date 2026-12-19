import StationaryHorizon.HorizontalJumps
import StationaryHorizon.ProfileScaling

open PathLaws PathLaws.DL.Draft PathLaws.Queues MeasureTheory Filter Set
open scoped Topology

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

/-- Distinct rational drifts force a jump in every open interval. -/
theorem exceptional_dense (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, Dense {d | Exceptional (landscapeValue g) d} := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp 0
  have hs (q : ℚ) : ∀ᵐ g ∂P.toMeasure, has_left_slope (G g q) (2*(q:ℝ)) := by
    have hb := (hH.fixed_direction hd q).2
    have hw := KPZHorizon.brownian_left_slope P.toMeasure _ _
      (brownian_unit_variance (B := fun g => G g q) hb)
    filter_upwards [hw] with g hg
    have hpos := Real.sqrt_pos.mpr hb.1
    simpa only [has_left_slope, scale_apply, ← mul_div_assoc,
      mul_inv_cancel_left₀ hpos.ne'] using hg.const_mul (Real.sqrt 2)
  filter_upwards [busemann_event hp,he,ae_all_iff.mpr hs] with g h hv hs'
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨q,ha,hq⟩ := exists_rat_btwn hab
  obtain ⟨r,hr,hb⟩ := exists_rat_btwn hq
  by_contra hn
  have heq : G g q = G g r := by
    apply Subtype.ext
    ext x
    have hsub : Ioo a b ⊆ (directionJumps g (x,0) (0,0))ᶜ :=
      fun d hd hne => hn ⟨d,⟨(x,0),(0,0),hne⟩,hd⟩
    rw [← (hv q x).1, ← (hv r x).1]
    exact h.constant_off_jumps _ _ isPreconnected_Ioo hsub ⟨ha,hq⟩ ⟨ha.trans hr,hb⟩ _ _
  have hl := hs' q
  rw [heq] at hl
  have hh := tendsto_nhds_unique hl (hs' r)
  linarith

end StationaryHorizon
