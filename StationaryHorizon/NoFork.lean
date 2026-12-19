import StationaryHorizon.RationalForks
import StationaryHorizon.UniqueMax

open Set Filter MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {d t : ℝ} {σ : BusemannSide}
    {P : ProbabilityMeasure LandscapeField}

def NoFork (g : LandscapeField) (p : SpaceTimePoint) :=
  ∀ d σ, ¬ Nonunique g p d σ

theorem NoFork.eq (hn : NoFork g p) (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (ht : p.2 < t) : signedRay g d σ .left p t = signedRay g d σ .right p t := by
  have hl := h.extreme d σ .left ht
  have hr := h.extreme d σ .right ht
  exact le_antisymm (hl.2 _ hr.1) (le_of_not_gt fun he => hn d σ ⟨t,ht,he⟩)

theorem NoFork.unique (hn : NoFork g p) (h : BusemannEvent g)
    (ht : p.2 < t) {x y : ℝ} (hx : Calibrated g d σ p (x,t)) (hy : Calibrated g d σ p (y,t)) :
    x = y := by
  have hp (z : ℝ) (hz : Calibrated g d σ p (z,t)) : signedRay g d σ .left p t = z := by
    have hm := (h.maxes_iff ht).mpr hz
    apply le_antisymm ((h.extreme d σ .left ht).2 _ hm)
    rw [hn.eq h d σ ht]
    exact (h.extreme d σ .right ht).2 _ hm
  exact (hp _ hx).symm.trans (hp _ hy)

/-- Theorem 6.1(i), simultaneously in the sign and direction for a
prescribed start. -/
theorem fixed_no_fork (hp : IsDirectedLandscapeLaw P) (p : SpaceTimePoint) :
    ∀ᵐ g ∂P.toMeasure, NoFork g p := by
  have aux (q r : ℚ) : ∀ᵐ g ∂P.toMeasure, p.2 < (r:ℝ) →
      (signedMaxes g q .right p r).Subsingleton := by
    by_cases hr : p.2 < (r:ℝ)
    · exact (fixed_unique_max hp hr q).mono fun _ hw _ => hw
    exact .of_forall fun _ hw => (hr hw).elim
  filter_upwards [busemann_event hp,ae_all_iff.mpr fun q => ae_all_iff.mpr (aux q)] with g h hu
  intro d σ hf
  obtain ⟨q,hq⟩ := (h.rational_forks p).1.mp ⟨d,σ,hf⟩
  obtain ⟨r,hr,hlt⟩ := hq.rational_time h
  exact (show signedRay g q .right .left p r < signedRay g q .right .right p r from hlt).ne
    (hu q r hr (h.extreme q .right .left hr).1 (h.extreme q .right .right hr).1)

structure OrderedEvent (g : LandscapeField) : Prop extends RayEvent g where
  rational : ∀ x s : ℚ, NoFork g (x,s)

theorem ordered_event (hp : IsDirectedLandscapeLaw P) : ∀ᵐ g ∂P.toMeasure, OrderedEvent g := by
  filter_upwards [ray_event hp,ae_all_iff.mpr fun x : ℚ => ae_all_iff.mpr fun s : ℚ =>
    fixed_no_fork hp (x,s)] with g h hn
  exact ⟨h,hn⟩

end StationaryHorizon
