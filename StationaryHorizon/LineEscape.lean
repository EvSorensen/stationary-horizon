import StationaryHorizon.RayOrder
import StationaryHorizon.RayConsistency
import StationaryHorizon.HorizontalJumps

open Set Filter MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField} {g : LandscapeField} {t d z : ℝ}
    {p : SpaceTimePoint} {σ : BusemannSide}

def LineEscape (g : LandscapeField) (t : ℝ) : Prop :=
  ∀ x y : ℝ, x < y →
    let F := fun d => busemann (landscapeValue g) d .right (y,t) (x,t)
    Tendsto F atTop atTop ∧ Tendsto F atBot atBot

theorem line_escape (hp : IsDirectedLandscapeLaw P) (t : ℝ) :
    ∀ᵐ g ∂P.toMeasure, LineEscape g t := by
  obtain ⟨G,hm,hd,hH,he⟩ := busemann_line hp t
  filter_upwards [busemann_event hp,he,hH.all_increment_limits hd] with g h hv hl
  intro x y hxy
  have hi := fun d => (HorizontalVersion.increment hv h x y d).1
  simp only [hi]
  exact (hl x y hxy).2

/-- Compare a maximizing endpoint z with an arbitrary competitor y
and charge the loss to the direction-zero profile. -/
private theorem charge (h : BusemannEvent g) (hp : p.2 < t)
    (hz : Calibrated g d σ p (z,t)) (y : ℝ) :
    busemann (landscapeValue g) d σ (y,t) (z,t) -
      busemann (landscapeValue g) 0 .right (y,t) (z,t) ≤
      busemann (landscapeValue g) 0 .right p (y,t) - landscapeValue g p.1 p.2 y t := by
  have hl := h.weight_le 0 .right (p := p) (q := (z,t)) hp
  have hu := h.dominates d σ hp (z,t) y
  unfold Calibrated at hz
  dsimp only at hz hl
  linarith only [hz,hl,hu,h.add 0 .right p (y,t) (z,t)]

theorem LineEscape.ray (he : LineEscape g t) (h : BusemannEvent g) (hp : p.2 < t)
    (σ S : BusemannSide) :
    Tendsto (fun d => signedRay g d σ S p t) atTop atTop ∧
    Tendsto (fun d => signedRay g d σ S p t) atBot atBot := by
  let W := busemann (landscapeValue g) 0 .right
  let B := fun y => W p (y,t) - landscapeValue g p.1 p.2 y t
  constructor
  · apply tendsto_atTop.mpr
    intro x
    let y := x+1
    have hxy : x < y := lt_add_one _
    obtain ⟨a,ha⟩ := ((he x y hxy).1.eventually (eventually_gt_atTop
      (B y + W (y,t) (x,t)))).exists
    filter_upwards [eventually_gt_atTop a,eventually_gt_atTop 0] with d hd hd'
    by_contra! hz
    let z := signedRay g d σ S p t
    have hc := charge h hp (h.ray_weight d σ S hp) y
    have hl := h.compare (σ := .right) (τ := σ) (Or.inl hd) hxy.le t
    have hr := h.compare (σ := .right) (τ := σ) (Or.inl hd') (show z ≤ x from hz.le) t
    dsimp only [B,W] at ha
    linarith only [ha,hc,hl,hr,h.add d σ (y,t) (x,t) (z,t),h.add 0 .right (y,t) (x,t) (z,t)]
  · apply tendsto_atBot.mpr
    intro y
    let x := y-1
    have hxy : x < y := sub_lt_self _ one_pos
    obtain ⟨a,ha⟩ := ((he x y hxy).2.eventually (eventually_lt_atBot
      (W (y,t) (x,t) - B x))).exists
    filter_upwards [eventually_lt_atBot a,eventually_lt_atBot 0] with d hd hd'
    by_contra! hz
    let z := signedRay g d σ S p t
    have hc := charge h hp (h.ray_weight d σ S hp) x
    have hl := h.compare (σ := σ) (τ := .right) (Or.inl hd) hxy.le t
    have hr := h.compare (σ := σ) (τ := .right) (Or.inl hd') (show y ≤ z from hz.le) t
    have rev (b : ℝ) (τ : BusemannSide) : busemann (landscapeValue g) b τ (x,t) (z,t) =
        -(busemann (landscapeValue g) b τ (z,t) (y,t) +
          busemann (landscapeValue g) b τ (y,t) (x,t)) := by
      linarith only [h.add b τ (z,t) (y,t) (x,t),h.add b τ (x,t) (z,t) (x,t),
        h.add b τ (x,t) (x,t) (x,t)]
    dsimp only [B,W] at ha
    linarith only [ha,hc,hl,hr,rev d σ,rev 0 .right]

end StationaryHorizon
