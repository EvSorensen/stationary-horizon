import StationaryHorizon.SignedGeodesics
import StationaryHorizon.RayOrder

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {a b d R : ℝ}
    {ι : Type*} {l : Filter ι} {z u : ι → ℝ}

/-- At a common later time, a compact set of initial points has a
bounded image. Restarting there reduces uniform comparison at infinity
to the speeds of just two fixed rays. -/
theorem RayEvent.endpoint_bounds (h : RayEvent g) (hR : 0 ≤ R) (ha : a < d) (hb : d < b)
    (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d)) :
    ∀ᶠ i in l, ∀ p, inBox R p →
      signedRay g a .right .left p (u i) ≤ z i ∧
      z i ≤ signedRay g b .right .right p (u i) := by
  let T := R+1
  have hp : 0 < T := by unfold T; positivity
  obtain ⟨A,_,hA⟩ := h.maxes_bound a .right hp.le
  obtain ⟨B,_,hB⟩ := h.maxes_bound b .right hp.le
  have hl := (h.signed_geodesic a .right .left (A,T)).1.2.comp hu
  have hr := (h.signed_geodesic b .right .right (-B,T)).1.2.comp hu
  obtain ⟨c,hac,hcd⟩ := exists_between ha
  obtain ⟨e,hde,heb⟩ := exists_between hb
  have he := ((hl.eventually (gt_mem_nhds hac)).and (hz.eventually (lt_mem_nhds hcd))).mono
    fun _ hi => hi.1.trans hi.2
  have he' := ((hz.eventually (gt_mem_nhds hde)).and (hr.eventually (lt_mem_nhds heb))).mono
    fun _ hi => hi.1.trans hi.2
  filter_upwards [he,he',hu.eventually (eventually_gt_atTop T)] with i h₁ h₂ hi
  intro p hbox
  have ht : p.2 < T := ((le_abs_self _).trans hbox.2).trans_lt (lt_add_one R)
  have hbox' := inBox_iff.mpr ((inBox_iff.mp hbox).trans (lt_add_one R).le)
  have h₃ := (abs_le.mp (hA p T _ hbox' (abs_of_pos hp).le ht
    (h.extreme a .right .left ht).1)).2
  have h₄ := (abs_le.mp (hB p T _ hbox' (abs_of_pos hp).le ht
    (h.extreme b .right .right ht).1)).1
  have h₅ : signedRay g a .right .left (A,T) (u i) < z i :=
    (div_lt_div_iff_of_pos_right (hp.trans hi)).mp h₁
  have h₆ : z i < signedRay g b .right .right (-B,T) (u i) :=
    (div_lt_div_iff_of_pos_right (hp.trans hi)).mp h₂
  rw [h.ray_restart a .right .left ht.le hi,h.ray_restart b .right .right ht.le hi]
  exact ⟨(h.start_order a .right .left hi h₃).trans h₅.le,
    h₆.le.trans (h.start_order b .right .right hi h₄)⟩

end StationaryHorizon
