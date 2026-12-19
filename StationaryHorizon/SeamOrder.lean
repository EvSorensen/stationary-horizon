import StationaryHorizon.RayConsistency
import StationaryHorizon.GeodesicPath

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {x y w z t u : ℝ} {S : BusemannSide}

/-- Between ordered endpoints, the more extreme endpoint has its
extreme seam no farther in than any seam to the other endpoint. -/
theorem RegularLandscape.seam_order (h : RegularLandscape g) (hp : p.2 < t) (ht : t < u)
    (hxy : Farther S x y) (hw : Extreme S (seamSet g p (x,u) t) w)
    (hz : z ∈ seamSet g p (y,u) t) : Farther S w z := by
  by_contra hn
  have hcross : landscapeValue g w t x u + landscapeValue g z t y u ≤
      landscapeValue g z t x u + landscapeValue g w t y u := by
    cases S with
    | left =>
      have hzw := le_of_not_ge (show ¬ w ≤ z from hn)
      rw [add_comm]
      exact h.ordered t u ht z w x y hzw hxy
    | right =>
      have hwz := le_of_not_ge (show ¬ z ≤ w from hn)
      rw [add_comm (landscapeValue g z t x u)]
      exact h.ordered t u ht w z y x hwz hxy
  apply hn
  apply hw.2 z
  have hw' := hw.1
  simp only [seamSet,mem_ofPred_eq] at hz hw' ⊢
  linarith only [hcross,hw',hz,h.metric.triangle hp ht p.1 z x,h.metric.triangle hp ht p.1 w y]

theorem GeodesicOn.seam {f : ℝ → ℝ} (hf : GeodesicOn g f (Icc p.2 u))
    (hp : p.2 < t) (ht : t < u) (hs : f p.2 = p.1) :
    f t ∈ seamSet g p (f u,u) t := by
  have hst := (hp.trans ht).le
  have he := hf.2 (left_mem_Icc.mpr hst) (show t ∈ Icc p.2 u from ⟨hp.le,ht.le⟩)
    (right_mem_Icc.mpr hst) hp ht
  unfold leg at he
  rw [hs] at he
  exact he

theorem BusemannEvent.ray_vs_finite (h : BusemannEvent g) (d : ℝ) (σ S : BusemannSide)
    {f : ℝ → ℝ} (hg : GeodesicOn g f (Icc p.2 u)) (hs : f p.2 = p.1)
    (he : Farther S (signedRay g d σ S p u) (f u)) {t : ℝ} (hp : p.2 ≤ t) (ht : t < u) :
    Farther S (signedRay g d σ S p t) (f t) := by
  rcases hp.eq_or_lt with rfl|hp
  · rw [signedRay_start,hs]
    exact Farther.refl _ _
  exact h.regular.seam_order hp ht he (h.consistent d σ S hp ht).1
    (hg.seam hp ht hs)

end StationaryHorizon
