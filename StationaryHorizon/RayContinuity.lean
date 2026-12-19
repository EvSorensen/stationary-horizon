import StationaryHorizon.GeodesicPath
import StationaryHorizon.MaxesBound
import StationaryHorizon.ShortTime

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {f : ℝ → ℝ} {d a ε : ℝ} {σ : BusemannSide}

private theorem small_distance {x y B w r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hd : r < ε^2/2/(|B|+1)) (hb : |w| ≤ B)
    (hl : w + (x-y)^2/r ≤ ε^2/2/r) : dist x y < ε := by
  have hs : (x-y)^2/r ≤ ε^2/2/r + (|B|+1) := by
    linarith only [hl,(abs_le.mp hb).1,le_abs_self B]
  have hh := (div_le_iff₀ hr).mp hs
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at hh
  have ht := (lt_div_iff₀ (by positivity : 0 < |B|+1)).mp hd
  rw [Real.dist_eq]
  nlinarith only [he,hh,ht,sq_abs (x-y)]

/-- Equicontinuity of all calibrated segments inside a box. -/
theorem BusemannEvent.short_segment (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (a : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : SpaceTimePoint), inBox a p → inBox a q →
      p.2 < q.2 → q.2-p.2 < δ → Calibrated g d σ p q → dist p.1 q.1 < ε := by
  obtain ⟨C,hc⟩ := h.regular.bound
  obtain ⟨δ,hd,hw⟩ := hc.short_time a (show 0 < ε^2/2 by positivity)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : SpaceTimePoint × SpaceTimePoint) a
    ).exists_bound_of_continuousOn (h.continuous d σ).continuousOn
  refine ⟨min δ (ε^2/2/(|B|+1)),by positivity,?_⟩
  intro p q hp hq ht hδ heq
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hδ
  have hm : (p,q) ∈ Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) a := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (inBox_iff.mp hp) (inBox_iff.mp hq)
  have hb : ‖busemann (landscapeValue g) d σ p q‖ ≤ B := hB (p,q) hm
  unfold Calibrated at heq
  rw [Real.norm_eq_abs,← heq] at hb
  exact small_distance he (sub_pos.mpr ht) hr hb
    (abs_le.mp (hw _ _ _ _ hp.1 hq.1 hp.2 hq.2 ht hl.le)).2

theorem CalibratedRay.continuous (hf : CalibratedRay g d σ p f) (h : BusemannEvent g) :
    ContinuousOn f (Ici p.2) := by
  intro t ht
  let a := ‖p‖+|t|+1
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : inBox a p := inBox_iff.mpr (by unfold a; linarith [abs_nonneg t])
  obtain ⟨M,hM,hm⟩ := h.maxes_bound d σ ha
  have box (u : ℝ) (hu : p.2 ≤ u) (hut : dist u t < 1) : inBox (max M a) (f u,u) := by
    have hua : |u| ≤ a := by
      rw [Real.dist_eq] at hut
      unfold a
      linarith only [abs_add_le (u-t) t,show |u-t+t| = |u| by rw [sub_add_cancel],hut,norm_nonneg p]
    refine ⟨?_,hua.trans (le_max_right _ _)⟩
    rcases hu.eq_or_lt with rfl|hlt
    · rw [hf.1]
      exact hp.1.trans (le_max_right _ _)
    exact (hm p u (f u) hp hua hlt ((h.maxes_iff hlt).mpr (hf.from_start hlt))).trans
      (le_max_left _ _)
  have hb := box t ht (by simp)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := h.short_segment d σ (max M a) he
  refine ⟨min 1 δ,by positivity,?_⟩
  intro u hu hut
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hut
  have hb' := box u hu h₁
  rw [Real.dist_eq] at h₂
  rcases lt_trichotomy u t with hlt|rfl|hgt
  · exact hs (f u,u) (f t,t) hb' hb hlt (by linarith only [(abs_lt.mp h₂).1] : t-u < δ)
      (hf.2 hu hlt)
  · simpa using he
  · rw [dist_comm]
    exact hs (f t,t) (f u,u) hb hb' hgt (abs_lt.mp h₂).2 (hf.2 ht hgt)

theorem CalibratedRay.geodesic (hf : CalibratedRay g d σ p f) (h : BusemannEvent g) :
    SemiGeodesic g p f :=
  ⟨hf.1,hf.continuous h,fun _ _ _ hs _ _ hst htu => hf.weight h hs hst htu⟩

end StationaryHorizon
