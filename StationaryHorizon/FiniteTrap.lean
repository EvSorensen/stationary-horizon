import StationaryHorizon.EndpointBounds
import StationaryHorizon.SeamOrder
import StationaryHorizon.RayStick

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {d R t : ℝ}
    {ι : Type*} {l : Filter ι} {z u : ι → ℝ}

/-- Uniform version of Theorem 6.5(i). The complete finite path inside
the time window lies between the two outer rays, eventually and
simultaneously for every initial point and choice of finite geodesic. -/
theorem RayEvent.finite_trap (h : RayEvent g) (hR : 0 ≤ R)
    (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d)) :
    ∀ᶠ i in l, ∀ p, inBox R p → ∀ f : ℝ → ℝ,
      GeodesicOn g f (Icc p.2 (u i)) → f p.2 = p.1 → f (u i) = z i →
      ∀ t, p.2 ≤ t → |t| ≤ R →
        signedRay g d .left .left p t ≤ f t ∧ f t ≤ signedRay g d .right .right p t := by
  obtain ⟨ε,he,hw⟩ := h.ray_stick d hR
  let a := d-ε/2
  let b := d+ε/2
  have ha : a ∈ BusemannSide.left.interval d ε := by
    change d-ε < a ∧ a < d
    unfold a
    constructor <;> linarith
  have hb : b ∈ BusemannSide.right.interval d ε := by
    change d < b ∧ b < d+ε
    unfold b
    constructor <;> linarith
  filter_upwards [h.endpoint_bounds hR (show a < d from ha.2) (show d < b from hb.1) hu hz,
    hu.eventually (eventually_gt_atTop R)] with i hi hi'
  intro p hp f hf hs hq t hpt ht
  obtain ⟨hl,hr⟩ := hi p hp
  rw [← hq] at hl hr
  have htu := ((le_abs_self t).trans ht).trans_lt hi'
  rw [← hw .left a ha .right .left p t hp ht, ← hw .right b hb .right .right p t hp ht]
  exact ⟨h.ray_vs_finite a .right .left hf hs hl hpt htu,
    h.ray_vs_finite b .right .right hf hs hr hpt htu⟩

theorem RayEvent.finite_limits (h : RayEvent g) [l.NeBot] (ht : p.2 ≤ t)
    (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d))
    {f : ι → ℝ → ℝ} (hf : ∀ᶠ i in l,
      GeodesicOn g (f i) (Icc p.2 (u i)) ∧ f i p.2 = p.1 ∧ f i (u i) = z i) :
    signedRay g d .left .left p t ≤ liminf (fun i => f i t) l ∧
    liminf (fun i => f i t) l ≤ limsup (fun i => f i t) l ∧
    limsup (fun i => f i t) l ≤ signedRay g d .right .right p t := by
  have hbox := h.finite_trap (show 0 ≤ ‖p‖+|t| by positivity) hu hz
  have he := (hbox.and hf).mono fun i hi =>
    hi.1 p (inBox_iff.mpr (le_add_of_nonneg_right (abs_nonneg t))) (f i)
      hi.2.1 hi.2.2.1 hi.2.2.2 t ht (le_add_of_nonneg_left (norm_nonneg p))
  have ha : l.IsBoundedUnder (· ≤ ·) (fun i => f i t) := ⟨_,eventually_map.mpr (he.mono fun _ hi => hi.2)⟩
  have hb : l.IsBoundedUnder (· ≥ ·) (fun i => f i t) := ⟨_,eventually_map.mpr (he.mono fun _ hi => hi.1)⟩
  exact ⟨le_liminf_of_le ha.isCoboundedUnder_ge (he.mono fun _ hi => hi.1),
    liminf_le_limsup ha hb,limsup_le_of_le hb.isCoboundedUnder_le (he.mono fun _ hi => hi.2)⟩

end StationaryHorizon
