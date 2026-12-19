import StationaryHorizon.FiniteTrap

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {d s t T : ℝ}
    {ι : Type*} {l : Filter ι} {z u : ι → ℝ}

theorem DirectedRay.between {f : ℝ → ℝ} (hf : DirectedRay g p d f) (h : RayEvent g)
    (ht : p.2 ≤ t) :
    signedRay g d .left .left p t ≤ f t ∧ f t ≤ signedRay g d .right .right p t := by
  obtain ⟨v,hv⟩ := (h.finite_trap (show 0 ≤ ‖p‖+|t| by positivity)
    (u := id) (z := f) tendsto_id hf.2).exists
  exact hv p (inBox_iff.mpr (le_add_of_nonneg_right (abs_nonneg t))) f
    (hf.1.2.mono Icc_subset_Ici_self) hf.1.1 rfl t ht (le_add_of_nonneg_left (norm_nonneg p))

theorem RayEvent.outer_rays (h : RayEvent g) (p : SpaceTimePoint) (d : ℝ) :
    DirectedRay g p d (signedRay g d .left .left p) ∧
      DirectedRay g p d (signedRay g d .right .right p) ∧
      ∀ f, DirectedRay g p d f → ∀ t ≥ p.2,
        signedRay g d .left .left p t ≤ f t ∧ f t ≤ signedRay g d .right .right p t :=
  ⟨(h.signed_geodesic d .left .left p).1,(h.signed_geodesic d .right .right p).1,
    fun _ hf _ ht => hf.between h ht⟩

/-- Theorem 6.5(ii). Agreement on the observation interval suffices.
The rays need not agree after the upper endpoint. -/
theorem RayEvent.finite_agreement (h : RayEvent g) {K : Set SpaceTimePoint}
    (hk : IsCompact K) (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d))
    {f : ℝ → ℝ} (hs : ∀ p ∈ K, p.2 ≤ s)
    (he : ∀ p ∈ K, ∀ k, DirectedRay g p d k → EqOn k f (Icc s T)) :
    ∀ᶠ i in l, ∀ p ∈ K, ∀ k : ℝ → ℝ, GeodesicOn g k (Icc p.2 (u i)) →
      k p.2 = p.1 → k (u i) = z i → EqOn k f (Icc s T) := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  let R := |a|+|s|+|T|
  have hR : 0 ≤ R := by unfold R; positivity
  filter_upwards [h.finite_trap hR hu hz] with i hi
  intro p hp k hg hf hq t ht
  have hbox : inBox R p := inBox_iff.mpr (by
    unfold R
    linarith only [ha p hp,le_abs_self a,abs_nonneg s,abs_nonneg T])
  have hb : |t| ≤ R := by
    unfold R
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,abs_nonneg a,neg_le_abs s,le_abs_self T,
      abs_nonneg s,abs_nonneg T]
  have hh := hi p hbox k hg hf hq t ((hs p hp).trans ht.1) hb
  obtain ⟨hl,hr,_⟩ := h.outer_rays p d
  rw [he p hp _ hl ht, he p hp _ hr ht] at hh
  exact le_antisymm hh.2 hh.1

theorem RayEvent.unique_agreement (h : RayEvent g)
    (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d))
    {f : ℝ → ℝ} (he : ∀ k, DirectedRay g p d k → EqOn k f (Ici p.2)) (T : ℝ) :
    ∀ᶠ i in l, ∀ k : ℝ → ℝ, GeodesicOn g k (Icc p.2 (u i)) →
      k p.2 = p.1 → k (u i) = z i → EqOn k f (Icc p.2 T) := by
  have hh := h.finite_agreement (K := {p}) (f := f) (s := p.2) (T := T)
    isCompact_singleton hu hz (by simp) (by
      rintro q (rfl : q = p) k hk
      exact (he _ hk).mono Icc_subset_Ici_self)
  exact hh.mono fun _ hi => hi p rfl

end StationaryHorizon
