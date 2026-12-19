import StationaryHorizon.RayConsistency
import StationaryHorizon.RaySpeed
import StationaryHorizon.RayContinuity
import StationaryHorizon.Splice

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {f : ℝ → ℝ}
    {d s t u : ℝ} {σ S : BusemannSide}

theorem CalibratedRay.directed (hf : CalibratedRay g d σ p f) (h : RayEvent g) :
    DirectedRay g p d f :=
  ⟨hf.geodesic h.toBusemannEvent,h.speed (x := p.1) (s := p.2) (σ := σ)
    ((eventually_gt_atTop p.2).mono fun _ ht => hf.from_start ht)⟩

/-- Theorem 5.9(ii), including every subsegment, without imposing
uniqueness of any maximizing point or connecting path. -/
theorem RayEvent.spliced_geodesic (h : RayEvent g) {r : ℕ → ℝ}
    (hr : StrictMono r) (hr₀ : r 0 = p.2) (htop : Tendsto r atTop atTop)
    (hf : f p.2 = p.1)
    (hz : ∀ n, f (r (n+1)) ∈ signedMaxes g d σ (f (r n),r n) (r (n+1)))
    (hg : ∀ n, GeodesicOn g f (Icc (r n) (r (n+1)))) :
    DirectedRay g p d f ∧ CalibratedRay g d σ p f ∧
      ∀ t u, p.2 ≤ t → t < u → f u ∈ signedMaxes g d σ (f t,t) u := by
  have hc := h.splice hr hr₀ htop hf hz hg
  exact ⟨hc.directed h,hc,fun t u ht hu =>
    (h.maxes_iff (p := (f t,t)) hu).mpr (hc.2 ht hu)⟩

theorem BusemannEvent.ray_extreme (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    (hpt : p.2 ≤ t) (htu : t < u) :
    Extreme S (signedMaxes g d σ (signedRay g d σ S p t,t) u) (signedRay g d σ S p u) := by
  rw [h.ray_restart d σ S hpt htu]
  exact h.extreme d σ S htu

theorem BusemannEvent.signed_calibrated (h : BusemannEvent g)
    (d : ℝ) (σ S : BusemannSide) (p : SpaceTimePoint) :
    CalibratedRay g d σ p (signedRay g d σ S p) := by
  refine ⟨signedRay_start g d σ S p,?_⟩
  intro t u ht hu
  exact (h.maxes_iff (p := (signedRay g d σ S p t,t)) hu).mp (h.ray_extreme d σ S ht hu).1

/-- Theorem 5.9(iii) and (iv). The intermediate point is the extreme
maximizer of metric composition between every two points of the ray. -/
theorem RayEvent.signed_geodesic (h : RayEvent g) (d : ℝ) (σ S : BusemannSide)
    (p : SpaceTimePoint) :
    let f := signedRay g d σ S p
    DirectedRay g p d f ∧ CalibratedRay g d σ p f ∧
      (∀ t u, p.2 ≤ t → t < u → Extreme S (signedMaxes g d σ (f t,t) u) (f u)) ∧
      (∀ s t u, p.2 ≤ s → s < t → t < u → Extreme S (seamSet g (f s,s) (f u,u) t) (f t)) := by
  intro f
  have hc := h.signed_calibrated d σ S p
  refine ⟨hc.directed h,hc,fun _ _ ht hu => h.ray_extreme d σ S ht hu,?_⟩
  intro s t u hs hst htu
  have hi := (h.consistent d σ S (p := (f s,s)) hst htu).1
  dsimp only [f] at hi
  rwa [← h.ray_restart d σ S hs (hst.trans htu),← h.ray_restart d σ S hs hst] at hi

end StationaryHorizon
