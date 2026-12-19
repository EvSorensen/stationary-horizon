import StationaryHorizon.GeodesicPath
import StationaryHorizon.RegularDirections

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q r : SpaceTimePoint} {d u : ℝ} {σ : BusemannSide}
    {f k : ℝ → ℝ}

/-- Every geodesic of nonexceptional direction has the prescribed
Busemann weights, with no extremality assumption. -/
theorem DirectedRay.calibrated (hf : DirectedRay g p d f) (h : BusemannEvent g)
    (hd : ¬ Exceptional (landscapeValue g) d) (σ : BusemannSide) :
    CalibratedRay g d σ p f := by
  refine ⟨hf.1.1,?_⟩
  intro s t hs hst
  let K : Set SpaceTimePoint := {(f s,s),(f t,t)}
  have hk : IsCompact K := isCompact_singleton.insert _
  obtain ⟨v,hv,hw⟩ := ((eventually_gt_atTop t).and
    (h.compact_limit (u := id) (z := f) hd σ hk tendsto_id hf.2)).exists
  have he := hw (f s,s) (by simp [K]) (f t,t) (by simp [K])
  have ht := hs.trans hst.le
  have hu := ht.trans hv.le
  have hl := hf.1.2.2 hs ht hu hst hv
  unfold leg at hl
  unfold Calibrated
  dsimp only [id_eq] at he ⊢
  linarith only [he,hl]

theorem Calibrated.meeting_value (hp : Calibrated g d σ p r) (hq : Calibrated g d σ q r)
    (h : BusemannEvent g) :
    busemann (landscapeValue g) d σ p q = landscapeValue g p.1 p.2 r.1 r.2 -
      landscapeValue g q.1 q.2 r.1 r.2 := by
  unfold Calibrated at hp hq
  linarith only [hp,hq,h.add d σ p q r]

/-- Identification with the Rahman–Virág difference at every common
point after the starts. A later point on the common tail works as well. -/
theorem DirectedRay.meeting_value (hf : DirectedRay g p d f) (hk : DirectedRay g q d k)
    (h : BusemannEvent g) (hd : ¬ Exceptional (landscapeValue g) d)
    (hu : p.2 < u) (hv : q.2 < u) (he : f u = k u) (σ : BusemannSide) :
    busemann (landscapeValue g) d σ p q = landscapeValue g p.1 p.2 (f u) u -
      landscapeValue g q.1 q.2 (f u) u := by
  have hq := (hk.calibrated h hd σ).from_start hv
  rw [← he] at hq
  exact ((hf.calibrated h hd σ).from_start hu).meeting_value hq h

end StationaryHorizon
