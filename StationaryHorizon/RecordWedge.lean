import StationaryHorizon.RecordCoordinates

open Real Set
open scoped NNReal

namespace StationaryHorizon

private theorem wedge_algebra {a b j u v M : ℝ} (hp : 0 < M)
    (hu : √6*u = a-2*b-j) (hv : √2*v = a+j)
    (hx : a-b ≤ M) (hy : -b-j ≤ M) :
    u < M ∧ |v| ≤ 2*(M-u) := by
  have he : 2 < √6 := by norm_num [lt_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hq : √6 ≤ 2*√2 := by
    rw [sqrt_le_iff]
    norm_num [mul_pow]
  have ht : √6*u + √2*|v| ≤ 2*M := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]; linarith only [hu,hv,hx]
    · rw [abs_of_nonpos h]; linarith only [hu,hv,hy]
  have hl : u < M := by
    apply lt_of_mul_lt_mul_left _ (sqrt_nonneg 6)
    linarith only [ht,mul_lt_mul_of_pos_right he hp,mul_nonneg (sqrt_nonneg 2) (abs_nonneg v)]
  refine ⟨hl,le_of_mul_le_mul_left ?_ (by positivity : 0 < √2)⟩
  linarith only [ht,mul_lt_mul_of_pos_right he hp,
    mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hl.le)]

theorem wedgePair_mem {p : Quad WienerPath} {j : Bool} {n : ℝ≥0} {M : ℝ} (hp : 0 < M)
    (hx : ∀ v ≤ n, p.1.1 v - p.1.2 v ≤ M)
    (hy : ∀ v ≤ n, -p.1.2 v - pickLine j p.2 v ≤ M) :
    wedgePair j p ∈ wedge M 2 n := by
  have hw (v : ℝ≥0) (hv : v ≤ n) : (wedgePair j p).1 v < M ∧
      |(wedgePair j p).2 v| ≤ 2*(M-(wedgePair j p).1 v) := by
    refine wedge_algebra hp ?_ ?_ (hx v hv) (hy v hv)
    · simp only [wedgePair,diagPair,wienerLine,ContinuousMap.add_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      field_simp
      ring
    · simp only [wedgePair,diagPair,wienerLine,ContinuousMap.add_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      field_simp
  exact ⟨fun v hv => (hw v hv).1, fun v hv => (hw v hv).2⟩

theorem rightPath_mem {p : Quad WienerPath} {n : ℝ≥0} {M : ℝ} (hp : 0 < M)
    (hx : ∀ v ≤ n, p.1.1 v + p.2.1 v ≤ M) : rightPath p ∈ survives n M := by
  intro v hv
  have h : 1 < √2 := by norm_num [lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
  have he := mul_lt_mul_of_pos_right h hp
  simp only [rightPath,diagPair,wienerLine,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  rw [← add_div,div_lt_iff₀ (by positivity : 0 < √2)]
  linarith only [hx v hv,he]

end StationaryHorizon
