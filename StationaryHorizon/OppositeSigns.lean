import StationaryHorizon.CompactCoalescence
import StationaryHorizon.RegularGeodesic

open Filter Set

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {d : ℝ}
    {σ : BusemannSide} {f k : ℝ → ℝ}

/-- Once the paths from both starts have joined a reference path, any
later point on that path represents their Busemann difference. -/
theorem OrderedEvent.tail_difference (h : OrderedEvent g)
    (hf : CalibratedRay g d σ p f) (a b : SpaceTimePoint) :
    ∀ᶠ t in atTop, busemann (landscapeValue g) d σ a b =
      landscapeValue g a.1 a.2 (f t) t - landscapeValue g b.1 b.2 (f t) t := by
  have aux (r : SpaceTimePoint) : ∀ᶠ t in atTop, Calibrated g d σ r (f t,t) := by
    obtain ⟨T,hr,_,he⟩ := h.coalescence (h.signed_calibrated d σ .left r) hf
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [← he (show t ∈ Ici T from ht)]
    exact h.ray_weight d σ .left (hr.trans_le ht)
  filter_upwards [aux a,aux b] with t ha hb
  exact ha.meeting_value hb h.toBusemannEvent

/-- Even arbitrarily late meetings of paths with opposite signs
preclude a jump, regardless of their starting points. -/
theorem OrderedEvent.regular_of_meetings (h : OrderedEvent g)
    (hf : CalibratedRay g d .left p f) (hk : CalibratedRay g d .right q k)
    (he : ∃ᶠ t in atTop, f t = k t) : ¬ Exceptional (landscapeValue g) d := by
  rintro ⟨a,b,hn⟩
  obtain ⟨t,ht,hl,hr⟩ := (he.and_eventually ((h.tail_difference hf a b).and
    (h.tail_difference hk a b))).exists
  rw [ht] at hl
  exact hn (hl.trans hr.symm)

theorem OrderedEvent.opposite_separation (h : OrderedEvent g)
    (hd : Exceptional (landscapeValue g) d)
    (hf : CalibratedRay g d .left p f) (hk : CalibratedRay g d .right q k) :
    ∀ᶠ t in atTop, f t ≠ k t := by
  by_contra hn
  exact h.regular_of_meetings hf hk hn hd

theorem regular_signedRay (hd : ¬ Exceptional (landscapeValue g) d)
    (p : SpaceTimePoint) (S : BusemannSide) :
    signedRay g d .left S p = signedRay g d .right S p := by
  have he (a b : SpaceTimePoint) : busemann (landscapeValue g) d .left a b =
      busemann (landscapeValue g) d .right a b := by_contra fun hn => hd ⟨a,b,hn⟩
  funext t
  simp only [signedRay,signedMaxes,he]

end StationaryHorizon
