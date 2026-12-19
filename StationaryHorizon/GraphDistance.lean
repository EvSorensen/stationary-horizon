import StationaryHorizon.SegmentGraph

open Set Filter Metric TopologicalSpace
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {f : ℝ → ℝ}

/-- Hausdorff closeness controls the uniform distance on the common time
domain, with a threshold depending only on the reference path. -/
theorem Segment.uniform_graph (hf : Segment g p q f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r v : SpaceTimePoint} {k : ℝ → ℝ} (hk : Segment g r v k),
      dist hk.graph hf.graph < δ → ∀ t ∈ Icc r.2 v.2, t ∈ Icc p.2 q.2 → dist (k t) (f t) < ε := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.path.1) _ (half_pos he)
  refine ⟨min (ε / 2) δ,lt_min (half_pos he) hd,?_⟩
  intro r v k hk hw t ht ht'
  let x : SpaceTimePoint := (k t,t)
  have hx : x ∈ hk.graph := hk.graph_at ht
  obtain ⟨y,hy,heq⟩ := hf.graph.isCompact.exists_infDist_eq_dist hf.graph.nonempty x
  have hl := (NonemptyCompacts.lipschitz_infDist_const x).dist_le_mul hk.graph hf.graph
  simp only [infDist_zero_of_mem hx,dist_zero_left,Real.norm_eq_abs,
    abs_of_nonneg infDist_nonneg,NNReal.coe_one,one_mul] at hl
  have hxy : dist x y < min (ε/2) δ := heq ▸ hl.trans_lt hw
  rw [Prod.dist_eq,max_lt_iff] at hxy
  obtain ⟨hy',ey⟩ := hf.graph_iff.mp hy
  have h₁ : dist (k t) y.1 < ε/2 := (lt_min_iff.mp hxy.1).1
  have h₂ : dist (f y.2) (f t) < ε/2 := hu _ hy' _ ht'
    (by rw [dist_comm]; exact (lt_min_iff.mp hxy.2).2)
  rw [ey] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

end StationaryHorizon
