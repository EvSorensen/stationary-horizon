import StationaryHorizon.SegmentDeficit
import StationaryHorizon.ShortTime

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {ε : ℝ}

theorem BusemannEvent.deficit_continuousAt (h : BusemannEvent g) (hp : p.2 < q.2) :
    ContinuousAt (fun z : SpaceTimePoint × SpaceTimePoint => deficit g z.1 z.2) (p,q) :=
  (h.continuous 0 .right).continuousAt.sub (travel_continuousAt g hp)

private theorem parabolic_step {x y B w r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hd : r < ε^2/2/(|B|+1)) (hb : -B ≤ w)
    (hl : w + (x-y)^2/r ≤ ε^2/2/r) : dist x y < ε := by
  have hs : (x-y)^2/r ≤ ε^2/2/r + (|B|+1) := by
    linarith only [hl,hb,le_abs_self B]
  have hh := (div_le_iff₀ hr).mp hs
  rw [add_mul,div_mul_cancel₀ _ hr.ne'] at hh
  have ht := (lt_div_iff₀ (by positivity : 0 < |B|+1)).mp hd
  rw [Real.dist_eq]
  nlinarith only [he,hh,ht,sq_abs (x-y)]

/-- The same short-time estimate works for all segments with bounded
deficit, even if neither endpoint lies on a prescribed ray. -/
theorem BusemannEvent.short_deficit (h : BusemannEvent g) (a D : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : SpaceTimePoint, inBox a p → inBox a q →
      p.2 < q.2 → q.2-p.2 < δ → deficit g p q ≤ D → dist p.1 q.1 < ε := by
  obtain ⟨C,hc⟩ := h.regular.bound
  obtain ⟨δ,hd,hw⟩ := hc.short_time a (show 0 < ε^2/2 by positivity)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : SpaceTimePoint × SpaceTimePoint) a
    ).exists_bound_of_continuousOn (h.continuous 0 .right).continuousOn
  refine ⟨min δ (ε^2/2/(|B+D|+1)),by positivity,?_⟩
  intro p q hp hq ht hδ hd'
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hδ
  have hm : (p,q) ∈ Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) a := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (inBox_iff.mp hp) (inBox_iff.mp hq)
  have hb : ‖busemann (landscapeValue g) 0 .right p q‖ ≤ B := hB (p,q) hm
  rw [Real.norm_eq_abs] at hb
  unfold deficit travel at hd'
  exact parabolic_step he (sub_pos.mpr ht) hr (by linarith only [hd',(abs_le.mp hb).1])
    (abs_le.mp (hw _ _ _ _ hp.1 hq.1 hp.2 hq.2 ht hl.le)).2

end StationaryHorizon
