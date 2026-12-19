import StationaryHorizon.NoFork

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {x y d s r t u : ℝ} {σ : BusemannSide} {f k : ℝ → ℝ}

theorem CalibratedRay.future (hf : CalibratedRay g d σ (x,s) f) (hr : s ≤ r) :
    CalibratedRay g d σ (f r,r) f :=
  ⟨rfl,fun _ _ ht htu => hf.2 (hr.trans ht) htu⟩

private theorem through_rational (h : OrderedEvent g)
    (hf : CalibratedRay g d σ (x,s) f) (hk : CalibratedRay g d σ (y,s) k)
    (hxy : x < y) (hst : s < t) :
    ∃ p : SpaceTimePoint, NoFork g p ∧ p.2 < t ∧ ∃ z,
      Calibrated g d σ p (z,t) ∧ f t ≤ z ∧ z ≤ k t := by
  have hc : Tendsto f (𝓝[≥] s) (𝓝 (f s)) := (hf.continuous h.toBusemannEvent).continuousWithinAt (x := s) (show s ≤ s from le_rfl)
  have hd : Tendsto k (𝓝[≥] s) (𝓝 (k s)) := (hk.continuous h.toBusemannEvent).continuousWithinAt (x := s) (show s ≤ s from le_rfl)
  have hlt : f s < k s := by
    have ha : f s = x := hf.1
    have hb : k s = y := hk.1
    rwa [ha,hb]
  have he : ∀ᶠ v in 𝓝[>] s, f v < k v :=
    (hc.eventually_lt hd hlt).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨q,hsq,hq⟩ := exists_rat_btwn (lt_min hv hst)
  obtain ⟨hvq,hqt⟩ := lt_min_iff.mp hq
  have hfk : f q < k q := hv' ⟨hsq,hvq⟩
  obtain ⟨w,hfw,hwk⟩ := exists_rat_btwn hfk
  have hn := h.rational w q
  let z := signedRay g d σ .left (w,q) t
  refine ⟨(w,q),hn,hqt,z,h.ray_weight d σ .left (p := (w,q)) hqt,?_,?_⟩
  · have hm := (h.maxes_iff (p := (f q,q)) hqt).mpr (hf.2 hsq.le hqt)
    have hb : f t ≤ signedRay g d σ .right (f q,q) t :=
      (h.extreme d σ .right (p := (f q,q)) hqt).2 _ hm
    exact hb.trans ((h.start_order d σ .right hqt hfw.le).trans_eq
      (hn.eq h.toBusemannEvent d σ hqt).symm)
  · have hm := (h.maxes_iff (p := (k q,q)) hqt).mpr (hk.2 hsq.le hqt)
    have hb : signedRay g d σ .left (k q,q) t ≤ k t :=
      (h.extreme d σ .left (p := (k q,q)) hqt).2 _ hm
    exact (h.start_order d σ .left hqt hwk.le).trans hb

/-- Theorem 6.3(iv). After a meeting, either continuation maximizes
from the same rational point strictly between the original paths. -/
theorem OrderedEvent.meeting (h : OrderedEvent g)
    (hf : CalibratedRay g d σ (x,s) f) (hk : CalibratedRay g d σ (y,s) k)
    (hxy : x < y) (hst : s < t) :
    f t ≤ k t ∧ (f t = k t → ∀ u > t, f u = k u) := by
  obtain ⟨p,hn,hp,z,hz,hl,hr⟩ := through_rational h hf hk hxy hst
  refine ⟨hl.trans hr,?_⟩
  intro he u hu
  have hx := le_antisymm hl (hr.trans_eq he.symm)
  have hf' := hf.2 hst.le hu
  have hk' := hk.2 hst.le hu
  rw [hx] at hf'
  rw [← he,hx] at hk'
  exact hn.unique h.toBusemannEvent (hp.trans hu)
    (hz.join hf' h.toBusemannEvent hp hu) (hz.join hk' h.toBusemannEvent hp hu)

theorem OrderedEvent.cross_order (h : OrderedEvent g) (d : ℝ) (σ : BusemannSide)
    (hxy : x < y) (hst : s < t) :
    signedRay g d σ .right (x,s) t ≤ signedRay g d σ .left (y,s) t :=
  (h.meeting (h.signed_calibrated d σ .right (x,s))
    (h.signed_calibrated d σ .left (y,s)) hxy hst).1

end StationaryHorizon
