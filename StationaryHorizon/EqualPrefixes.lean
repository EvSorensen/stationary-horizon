import StationaryHorizon.RayMeeting

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {d e x y s t : ℝ} {σ τ : BusemannSide}
    {p q : SpaceTimePoint}

/-- Equality of the two horizontal increments forces both weight
inequalities to be equalities whenever the endpoints remain ordered. -/
theorem BusemannEvent.change_signs (h : BusemannEvent g)
    (he : d < e ∨ (d = e ∧ σ = .left ∧ τ = .right))
    (hp : p.2 < t) (hq : q.2 < t) (hxy : x ≤ y)
    (hw : busemann (landscapeValue g) d σ q p = busemann (landscapeValue g) e τ q p)
    (hx : Calibrated g e τ p (x,t)) (hy : Calibrated g d σ q (y,t)) :
    Calibrated g d σ p (x,t) ∧ Calibrated g e τ q (y,t) := by
  have hl := h.weight_le d σ (p := p) (q := (x,t)) hp
  have hr := h.weight_le e τ (p := q) (q := (y,t)) hq
  unfold Calibrated at hx hy ⊢
  constructor <;> linarith only [hw,hx,hy,hl,hr,h.compare he hxy t,
    h.add d σ q p (x,t),h.add d σ q (y,t) (x,t),
    h.add e τ q p (x,t),h.add e τ q (y,t) (x,t)]

theorem BusemannEvent.same_prefix (h : BusemannEvent g) {S : BusemannSide}
    (hp : p.2 < t) (he : signedRay g d σ S p t = signedRay g e τ S p t) :
    EqOn (signedRay g d σ S p) (signedRay g e τ S p) (Icc p.2 t) := by
  intro u hu
  rcases hu.2.eq_or_lt with rfl|hut
  · exact he
  rcases hu.1.eq_or_lt with rfl|hpu
  · rw [signedRay_start,signedRay_start]
  have hd := (h.consistent d σ S hpu hut).1
  rw [he] at hd
  exact hd.unique (h.consistent e τ S hpu hut).1

/-- Lemma 7.5. Equality of increments identifies both inner paths
up to any time when the faster one is still on the left. -/
theorem BusemannEvent.equal_prefixes (h : BusemannEvent g)
    (he : d < e ∨ (d = e ∧ σ = .left ∧ τ = .right))
    (hst : s < t)
    (hw : busemann (landscapeValue g) d σ (y,s) (x,s) =
      busemann (landscapeValue g) e τ (y,s) (x,s))
    (ho : signedRay g e τ .right (x,s) t ≤ signedRay g d σ .left (y,s) t) :
    EqOn (signedRay g d σ .right (x,s)) (signedRay g e τ .right (x,s)) (Icc s t) ∧
    EqOn (signedRay g d σ .left (y,s)) (signedRay g e τ .left (y,s)) (Icc s t) := by
  obtain ⟨hx,hy⟩ := h.change_signs he (p := (x,s)) (q := (y,s)) hst hst ho hw
    (h.ray_weight e τ .right hst) (h.ray_weight d σ .left hst)
  have hm := (h.maxes_iff (p := (x,s)) hst).mpr hx
  have hn := (h.maxes_iff (p := (y,s)) hst).mpr hy
  exact ⟨h.same_prefix hst (le_antisymm (h.ray_order .right hst he)
    ((h.extreme d σ .right (p := (x,s)) hst).2 _ hm)),
    h.same_prefix hst (le_antisymm (h.ray_order .left hst he)
    ((h.extreme e τ .left (p := (y,s)) hst).2 _ hn))⟩

end StationaryHorizon
