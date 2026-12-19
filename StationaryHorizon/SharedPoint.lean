import StationaryHorizon.CompactCoalescence
import StationaryHorizon.RegularGeodesic

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {d e x y s t : ℝ} {σ τ : BusemannSide}

def SharedPoint (g : LandscapeField) (x y s d : ℝ) (σ : BusemannSide)
    (e : ℝ) (τ : BusemannSide) :=
  ∃ t > s, CoalesceAt (signedRay g d σ .right (x,s)) (signedRay g d σ .left (y,s)) s t ∧
    CoalesceAt (signedRay g e τ .right (x,s)) (signedRay g e τ .left (y,s)) s t ∧
    signedRay g d σ .right (x,s) t = signedRay g e τ .right (x,s) t

theorem BusemannEvent.inner_difference (h : BusemannEvent g) (hst : s < t)
    (he : signedRay g d σ .right (x,s) t = signedRay g d σ .left (y,s) t) :
    let z := signedRay g d σ .right (x,s) t
    busemann (landscapeValue g) d σ (y,s) (x,s) =
      landscapeValue g y s z t - landscapeValue g x s z t := by
  have hl := h.ray_weight d σ .left (p := (y,s)) hst
  rw [← he] at hl
  exact hl.meeting_value (h.ray_weight d σ .right (p := (x,s)) hst) h

theorem SharedPoint.same_increment (hc : SharedPoint g x y s d σ e τ)
    (h : BusemannEvent g) :
    busemann (landscapeValue g) d σ (y,s) (x,s) = busemann (landscapeValue g) e τ (y,s) (x,s) := by
  obtain ⟨t,ht,h₁,h₂,he⟩ := hc
  have hl := h.inner_difference (d := d) (σ := σ) (x := x) (y := y) ht h₁.1.1.2
  have hr := h.inner_difference (d := e) (σ := τ) (x := x) (y := y) ht h₂.1.1.2
  rw [hl,hr,he]

/-- The two outer paths determine the common meeting point by squeezing
the other two paths between them. -/
theorem OrderedEvent.outer_meeting (h : OrderedEvent g)
    (hxy : x < y) (hde : d < e ∨ (d = e ∧ σ = .left ∧ τ = .right))
    (hst : s < t) (he : signedRay g d σ .right (x,s) t = signedRay g e τ .left (y,s) t) :
    SharedPoint g x y s d σ e τ := by
  let f := signedRay g d σ .right (x,s)
  let k := signedRay g e τ .left (y,s)
  have hf := h.signed_calibrated d σ .right (x,s)
  have hk := h.signed_calibrated e τ .left (y,s)
  obtain ⟨u,hu⟩ := first_intersection (s := s) (f := f) (k := k)
    (hf.continuous h.toBusemannEvent) (hk.continuous h.toBusemannEvent) ⟨t,hst.le,he⟩
  have hs : s < u := hu.1.1.lt_of_ne (by
    rintro rfl
    exact hxy.ne (hf.1.symm.trans (hu.1.2.trans hk.1)))
  have hf' : f u = signedRay g e τ .right (x,s) u :=
    le_antisymm (h.ray_order .right hs hde) ((h.cross_order e τ hxy hs).trans_eq hu.1.2.symm)
  have hk' : signedRay g d σ .left (y,s) u = k u :=
    le_antisymm (h.ray_order .left hs hde) (hu.1.2.symm.le.trans (h.cross_order d σ hxy hs))
  have h₁ := h.same_prefix (p := (x,s)) hs hf'
  have h₂ := h.same_prefix (p := (y,s)) hs hk'
  refine ⟨u,hs,h.coalesce_at hf (h.signed_calibrated d σ .left (y,s)) hxy hs ?_,
    h.coalesce_at (h.signed_calibrated e τ .right (x,s)) hk hxy hs ?_,hf'⟩
  · refine ⟨⟨hs.le,hu.1.2.trans hk'.symm⟩,?_⟩
    rintro v ⟨hv,hv'⟩
    rcases le_total u v with hvu|hvu
    · exact hvu
    exact hu.2 (show v ∈ {v | s ≤ v ∧ f v = k v} from ⟨hv,hv'.trans (h₂ ⟨hv,hvu⟩)⟩)
  · refine ⟨⟨hs.le,hf'.symm.trans hu.1.2⟩,?_⟩
    rintro v ⟨hv,hv'⟩
    rcases le_total u v with hvu|hvu
    · exact hvu
    exact hu.2 (show v ∈ {v | s ≤ v ∧ f v = k v} from ⟨hv,(h₁ ⟨hv,hvu⟩).trans hv'⟩)

end StationaryHorizon
