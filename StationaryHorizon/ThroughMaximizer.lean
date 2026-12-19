import StationaryHorizon.LeftSeam
import StationaryHorizon.RegularGeodesic
import StationaryHorizon.SignedGeodesics

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {d z t : ℝ} {σ : BusemannSide}

/-- Extend any calibrated segment, including one through an interior
maximizer, to a semi-infinite geodesic through the prescribed endpoint. -/
theorem BusemannEvent.through (h : BusemannEvent g)
    (hp : p.2 < q.2) (hc : Calibrated g d σ p q) :
    ∃ f, CalibratedRay g d σ p f ∧ f q.2 = q.1 := by
  let k := signedRay g d σ .left q
  let f := fun u => if u < q.2 then
      (if p.2 < u then seamPoint g p q u else p.1) else k u
  have hs : f p.2 = p.1 := by simp [f,hp]
  have ha (u : ℝ) (hu : q.2 ≤ u) : f u = k u := ite_eq_right hu.not_gt
  have hb (u : ℝ) (hu : p.2 < u) (hu' : u < q.2) : f u = seamPoint g p q u := by
    simp [f,hu,hu']
  have hk := h.signed_calibrated d σ .left q
  have hq : f q.2 = q.1 := (ha _ le_rfl).trans hk.1
  have hl (s : ℝ) (hps : p.2 ≤ s) (hsq : s < q.2) : Calibrated g d σ (f s,s) q := by
    rcases hps.eq_or_lt with rfl|hps
    · rw [hs,Prod.eta]
      exact hc
    rw [hb _ hps hsq]
    exact (hc.split (q := (seamPoint g p q s,s)) h hps hsq (h.left_seam hps hsq).1).2
  refine ⟨f,⟨hs,?_⟩,hq⟩
  intro s u hps hsu
  rcases le_or_gt q.2 s with hs'|hs'
  · rw [ha s hs',ha u (hs'.trans hsu.le)]
    exact hk.2 hs' hsu
  rcases lt_trichotomy u q.2 with hu|hu|hu
  · have hpu := hps.trans_lt hsu
    rw [hb _ hpu hu]
    have hm := (hc.split (q := (seamPoint g p q u,u)) h hpu hu (h.left_seam hpu hu).1).1
    rcases hps.eq_or_lt with rfl|hps
    · rw [hs,Prod.eta]
      exact hm
    rw [hb _ hps hs']
    exact (hm.split (q := (seamPoint g p q s,s)) h hps hsu (h.seam_inside hps hsu hu)).2
  · rw [hu,hq,Prod.eta]
    exact hl s hps hs'
  · rw [ha u hu.le]
    exact (hl s hps hs').join (hk.from_start hu) h hs' hu

theorem RayEvent.maxes_iff_ray (h : RayEvent g) (hd : ¬ Exceptional (landscapeValue g) d)
    (σ : BusemannSide) (hp : p.2 < t) :
    z ∈ signedMaxes g d σ p t ↔ ∃ f, DirectedRay g p d f ∧ f t = z := by
  rw [h.maxes_iff hp]
  constructor
  · intro hc
    obtain ⟨f,hf,he⟩ := h.through hp hc
    exact ⟨f,hf.directed h,he⟩
  · rintro ⟨f,hf,rfl⟩
    exact (hf.calibrated h.toBusemannEvent hd σ).from_start hp

theorem RayEvent.equality_iff_ray (h : RayEvent g) (hd : ¬ Exceptional (landscapeValue g) d)
    (σ : BusemannSide) (hp : p.2 < t) (q : SpaceTimePoint) :
    landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) q =
      busemann (landscapeValue g) d σ p q ↔ ∃ f, DirectedRay g p d f ∧ f t = z := by
  rw [← h.maxes_iff_ray hd σ hp,h.maxes_iff hp,Calibrated,← h.add d σ p (z,t) q]
  exact add_left_inj _

end StationaryHorizon
