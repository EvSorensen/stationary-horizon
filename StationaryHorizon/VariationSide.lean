import StationaryHorizon.FiniteStarts
import StationaryHorizon.SplitVariation

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {x s d : ℝ}

theorem OrderedEvent.gap_equal_of_meeting (h : OrderedEvent g) {y t : ℝ}
    (hxy : x < y) (ht : s < t)
    (he : signedRay g d .left .right (x,s) t = signedRay g d .right .left (y,s) t) :
    directionGap g s d x = directionGap g s d y := by
  have hp := (h.sign_equivalence s d hxy).2.mpr ⟨t,ht,he⟩
  exact by_contra fun hn => ((h.jump_iff x y s).mpr hn) hp

/-- For nearby starting points, convergence of the ray positions at
one rational time becomes exact equality by finiteness. -/
theorem FiniteCrossings.variation_side (hf : FiniteCrossings g) (h : OrderedEvent g)
    (hx : x ∈ VariationSet (directionGap g s d)) :
    SideSplit g (x,s) d .left ∨ SideSplit g (x,s) d .right := by
  by_contra hn
  unfold SideSplit at hn
  push Not at hn
  obtain ⟨⟨t,ht,he⟩,⟨u,hu,hk⟩⟩ := hn
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_min ht hu)
  have hl := h.same_prefix ht he (show (b:ℝ) ∈ Icc s t from ⟨hb.le,(lt_min_iff.mp hb').1.le⟩)
  have hr := h.same_prefix hu hk (show (b:ℝ) ∈ Icc s u from ⟨hb.le,(lt_min_iff.mp hb').2.le⟩)
  obtain ⟨y,hy,ey⟩ := ((show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin).and
    (hf.start_stick h d .left .right x hb).1).exists
  obtain ⟨z,hz,ez⟩ := ((show ∀ᶠ z in 𝓝[>] x, x < z from self_mem_nhdsWithin).and
    (hf.start_stick h d .right .left x hb).2).exists
  have hxy : y < x := hy
  have hxz : x < z := hz
  have hyz := (h.gap_equal_of_meeting hxy hb (ey.trans hl)).trans
    (h.gap_equal_of_meeting hxz hb (hr.trans ez.symm))
  let ε := min (x-y) (z-x)
  have hε : 0 < ε := lt_min (sub_pos.mpr hxy) (sub_pos.mpr hxz)
  have hm := h.gap_mono s d
  exact (hx ε hε).not_ge ((hm (show x+ε ≤ z by
    linarith only [show ε ≤ z-x from min_le_right _ _])).trans (hyz.symm.le.trans
      (hm (show y ≤ x-ε by linarith only [show ε ≤ x-y from min_le_left _ _]))))

theorem FiniteCrossings.variation_eq (hf : FiniteCrossings g) (h : OrderedEvent g) (s d : ℝ) :
    VariationSet (directionGap g s d) =
      {x | SideSplit g (x,s) d .left} ∪ {x | SideSplit g (x,s) d .right} := by
  ext x
  exact ⟨hf.variation_side h,fun hx => hx.elim h.side_variation h.side_variation⟩

end StationaryHorizon
