import StationaryHorizon.DriftWindow

open Set Filter
open scoped NNReal Topology

namespace StationaryHorizon

theorem record_neighborhood {a b c k : ℝ → ℝ} {x : ℝ}
    (hr : LocalRightRecord (a+c) x) (hl : LocalLeftRecord (b-a) x)
    (hk : LocalLeftRecord (b+k) x) :
    ∃ r s : ℚ, 0 < (s:ℝ).toNNReal ∧
      WindowRecord (readWindow r (s:ℝ).toNNReal a) (readWindow r (s:ℝ).toNNReal b)
        (readWindow r (s:ℝ).toNNReal c) (readWindow r (s:ℝ).toNNReal k) := by
  unfold LocalRightRecord at hr
  unfold LocalLeftRecord at hl hk
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (hr.and (hl.and hk))
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (show (0:ℝ) < ε/3 by positivity)
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show x - 2*(s:ℝ) < x - s by linarith)
  let u := (x-r)/(s:ℝ)
  have hu : u ∈ Icc (1:ℝ) 2 :=
    ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_iff₀ hs).mpr (by linarith)⟩
  have he : (r:ℝ) + s*u = x := by
    unfold u
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  refine ⟨r,s,Real.toNNReal_pos.mpr hs,u,hu,?_⟩
  simp only [readWindow,Real.coe_toNNReal _ hs.le,he]
  have hdist (y : ℝ) (hy : y ∈ Icc (0:ℝ) 3) : dist ((r:ℝ)+s*y) x < ε := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hr₁,hr₂,hs,hs',mul_nonneg hs.le hy.1,
      mul_le_mul_of_nonneg_left hy.2 hs.le]
  constructor
  · intro y hy
    have h := hh (hdist y ⟨hy.1,hy.2.trans (hu.2.trans (by norm_num))⟩)
    have hle : (r:ℝ)+s*y ≤ x := by linarith only [he,mul_le_mul_of_nonneg_left hy.2 hs.le]
    exact ⟨h.2.1 hle,h.2.2 hle⟩
  · intro y hy
    have h := hh (hdist y ⟨(zero_le_one.trans hu.1).trans hy.1,hy.2⟩)
    exact h.1 (by linarith only [he,mul_le_mul_of_nonneg_left hy.1 hs.le])

end StationaryHorizon
