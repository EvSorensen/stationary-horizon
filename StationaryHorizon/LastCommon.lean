import StationaryHorizon.SignedGeodesics
import StationaryHorizon.OppositeSigns
import StationaryHorizon.EqualPrefixes

open Set Filter

namespace StationaryHorizon

def SplitAt (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) :=
  ∃ f k, DirectedRay g p d f ∧ DirectedRay g p d k ∧ ∀ t > p.2, f t ≠ k t

def SideSplit (g : LandscapeField) (p : SpaceTimePoint) (d : ℝ) (S : BusemannSide) :=
  ∀ t > p.2, signedRay g d .left S p t ≠ signedRay g d .right S p t

variable {g : LandscapeField} {p : SpaceTimePoint} {d u : ℝ} {S : BusemannSide}

theorem SideSplit.split (hs : SideSplit g p d S) (h : RayEvent g) : SplitAt g p d :=
  ⟨_,_,(h.signed_geodesic d .left S p).1,(h.signed_geodesic d .right S p).1,hs⟩

theorem SideSplit.exceptional (hs : SideSplit g p d S) :
    Exceptional (landscapeValue g) d := by
  by_contra hd
  exact hs _ (lt_add_one p.2) (congrFun (regular_signedRay hd p S) _)

/-- Once the two choices of sign disagree for a fixed extreme, they
can never meet again. Restart at the last common point. -/
theorem BusemannEvent.last_common (h : BusemannEvent g) (hp : p.2 < u)
    (he : signedRay g d .left S p u ≠ signedRay g d .right S p u) :
    ∃ t ∈ Ico p.2 u, signedRay g d .left S p t = signedRay g d .right S p t ∧
      SideSplit g (signedRay g d .left S p t,t) d S := by
  let f := signedRay g d .left S p
  let k := signedRay g d .right S p
  have hc (σ : BusemannSide) :
      Continuous (fun v => signedRay g d σ S p (max p.2 v)) :=
    ((h.signed_calibrated d σ S p).continuous h).comp_continuous
      (by fun_prop) (fun v => le_max_left p.2 v)
  let A := Icc p.2 u ∩ {v | f (max p.2 v) = k (max p.2 v)}
  have ha : IsCompact A := isCompact_Icc.inter_right (isClosed_eq (hc .left) (hc .right))
  have hn : p.2 ∈ A := ⟨left_mem_Icc.mpr hp.le,by simp [f,k,signedRay_start]⟩
  obtain ⟨t,⟨⟨ht,htu⟩,hw⟩,hm⟩ := ha.exists_isGreatest ⟨p.2,hn⟩
  change f (max p.2 t) = k (max p.2 t) at hw
  rw [max_eq_right ht] at hw
  refine ⟨t,⟨ht,htu.lt_of_ne (fun e => he (e ▸ hw))⟩,hw,?_⟩
  intro v hv hmeet
  have hv' : t < v := hv
  have eq : f v = k v := by
    unfold f k at hw ⊢
    rw [h.ray_restart d .left S ht hv',h.ray_restart d .right S ht hv',← hw]
    exact hmeet
  rcases le_total v u with hvu|hvu
  · apply hv'.not_ge
    apply hm
    have hb := ht.trans hv'.le
    exact ⟨⟨hb,hvu⟩,by simpa only [mem_ofPred_eq,max_eq_right hb] using eq⟩
  exact he (h.same_prefix (p := p) (ht.trans_lt hv') eq ⟨hp.le,hvu⟩)

end StationaryHorizon
