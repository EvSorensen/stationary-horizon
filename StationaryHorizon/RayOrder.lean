import StationaryHorizon.ExtremeRay
import StationaryHorizon.EndpointEscape

open Filter Set PathLaws.Queues

namespace StationaryHorizon

variable {g : LandscapeField} {d e t x y s : ℝ} {σ τ : BusemannSide}
    {p : SpaceTimePoint}

private theorem extrema_le {f k : ℝ → ℝ} (h : increment_le f k) {S : BusemannSide}
    (hx : Extreme S (maximizers f) x) (hy : Extreme S (maximizers k) y) : x ≤ y := by
  by_contra! hlt
  have hw := crossed_maximizers h hx.1 hy.1 hlt
  cases S with
  | left => exact hlt.not_ge (hx.2 _ hw.1)
  | right => exact hlt.not_ge (hy.2 _ hw.2)

/-- Monotonicity in the signed direction for either extreme. -/
theorem BusemannEvent.ray_order (h : BusemannEvent g) (S : BusemannSide)
    (hp : p.2 < t) (he : d < e ∨ (d = e ∧ σ = .left ∧ τ = .right)) :
    signedRay g d σ S p t ≤ signedRay g e τ S p t := by
  refine extrema_le ?_ (h.extreme d σ S hp) (h.extreme e τ S hp)
  intro x y hxy
  have hm := h.compare he hxy.le t
  dsimp only [increment]
  linarith only [hm,h.add d σ (y,t) (x,t) (0,t),h.add e τ (y,t) (x,t) (0,t)]

/-- The same extreme is ordered in the starting point. -/
theorem BusemannEvent.start_order (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hst : s < t) (hxy : x ≤ y) :
    signedRay g d σ S (x,s) t ≤ signedRay g d σ S (y,s) t := by
  refine extrema_le ?_ (h.extreme d σ S (p := (x,s)) hst)
    (h.extreme d σ S (p := (y,s)) hst)
  intro a b hab
  dsimp only [increment]
  linarith only [h.regular.ordered s t hst x y a b hxy hab.le]

/-- The extreme selection is proper as a function of the starting point. -/
theorem BusemannEvent.start_escape (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hst : s < t) :
    Tendsto (fun x => signedRay g d σ S (x,s) t) atTop atTop ∧
    Tendsto (fun x => signedRay g d σ S (x,s) t) atBot atBot := by
  have hw (a : ℝ) := h.regular.escape hst _ _ (h.dominates d σ (p := (0,s)) hst (0,t)) a
  constructor
  · apply tendsto_atTop.mpr
    intro a
    filter_upwards [(hw a).1] with x hx
    exact (hx _ (h.extreme d σ S (p := (x,s)) hst).1).le
  · apply tendsto_atBot.mpr
    intro a
    filter_upwards [(hw a).2] with x hx
    exact (hx _ (h.extreme d σ S (p := (x,s)) hst).1).le

end StationaryHorizon
