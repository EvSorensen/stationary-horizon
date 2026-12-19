import StationaryHorizon.RayOrder
import StationaryHorizon.SignedSteps

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {a : ℝ}

/-- All signs and both extreme choices on a common box. -/
theorem BusemannEvent.local_ray_bound (h : BusemannEvent g) (d : ℝ) (ha : 0 ≤ a) :
    ∃ M : ℝ, a ≤ M ∧ ∀ e ∈ Ioo (d-1) (d+1), ∀ σ S p t, inBox a p → |t| ≤ a → p.2 < t →
      inBox M (signedRay g e σ S p t,t) := by
  obtain ⟨A,_,hA⟩ := h.maxes_bound (d-1) .left ha
  obtain ⟨B,_,hB⟩ := h.maxes_bound (d+1) .right ha
  let M := max a (max A B)
  have hl : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hr : B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm : a ≤ M := le_max_left _ _
  refine ⟨M,hm,?_⟩
  intro e he σ S p t hp ht hpt
  have h₁ := hA p t _ hp ht hpt (h.extreme (d-1) .left S hpt).1
  have h₂ := hB p t _ hp ht hpt (h.extreme (d+1) .right S hpt).1
  refine ⟨abs_le.mpr ⟨?_,?_⟩,ht.trans hm⟩
  · exact (abs_le.mp (h₁.trans hl)).1.trans (h.ray_order S hpt (.inl he.1))
  · exact (h.ray_order S hpt (.inl he.2)).trans (abs_le.mp (h₂.trans hr)).2

/-- Theorem 6.3(ii). Use compact stabilization only at the selected
endpoints and compare their extremality in the two maximizing sets. -/
theorem BusemannEvent.ray_stick (h : BusemannEvent g) (d : ℝ) (ha : 0 ≤ a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : BusemannSide, ∀ e ∈ σ.interval d ε, ∀ τ S p t,
      inBox a p → |t| ≤ a → signedRay g e τ S p t = signedRay g d σ S p t := by
  obtain ⟨M,hm,hM⟩ := h.local_ray_bound d ha
  obtain ⟨δ,hδ,hw⟩ := h.steps.compact_stick d
    (Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) M) (isCompact_closedBall _ _)
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro σ e he τ S p t hp ht
  by_cases hpt : p.2 < t
  · have hb (z : ℝ) (hz : inBox M (z,t)) :
        z ∈ signedMaxes g e τ p t ↔ z ∈ signedMaxes g d σ p t := by
      have hk : (p,(z,t)) ∈ Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) M := by
        rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
        exact max_le ((inBox_iff.mp hp).trans hm) (inBox_iff.mp hz)
      have eq := hw σ e (σ.mono (min_le_left _ _) he) τ (p,(z,t)) hk
      dsimp only at eq
      rw [h.maxes_iff hpt,h.maxes_iff hpt,Calibrated,Calibrated,eq]
    have h₁ := h.extreme e τ S hpt
    have h₂ := h.extreme d σ S hpt
    have hl := hM e (σ.bounds (σ.mono (min_le_right _ _) he)) τ S p t hp ht hpt
    have hr := hM d ⟨sub_lt_self _ one_pos,lt_add_one _⟩ σ S p t hp ht hpt
    exact (h₁.2 _ ((hb _ hr).mpr h₂.1)).antisymm (h₂.2 _ ((hb _ hl).mp h₁.1))
  · simp [signedRay,hpt]

end StationaryHorizon
