import StationaryHorizon.Hypograph
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Real Metric Set Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Hypographs in a spatial window with the vertical coordinate exp(height).
The bottom edge represents height minus infinity. -/
def expHypo (f : ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ M ∧ p.2 ∈ Icc 0 (exp (f p.1))}

def dip (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => min 0 (((n:ℝ)+1)*|x|-1), by fun_prop⟩

theorem dip_uc (n : ℕ) : IsUC (fun x => (dip n x : EReal)) := by
  refine ⟨(EReal.continuous_coe_iff.mpr (dip n).continuous).upperSemicontinuous,
    ⟨1,1,one_pos,one_pos,fun x => EReal.coe_le_coe_iff.mpr ?_⟩,⟨0,EReal.bot_lt_coe _⟩⟩
  exact (min_le_left _ _).trans (by positivity)

theorem dip_hausdorff_bound (n : ℕ) {M : ℝ} (hm : 1 ≤ M) :
    hausdorffDist (expHypo (dip n) M) (expHypo 0 M) ≤ 1/(n+1:ℝ) := by
  let r := 1/(n+1:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hrm : r ≤ M := le_trans ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    (by simp)) hm
  apply hausdorffDist_le_of_mem_dist hr.le
  · rintro ⟨x,y⟩ ⟨hx,hy,h'⟩
    exact ⟨(x,y),⟨hx,hy,h'.trans (Real.exp_le_exp.mpr (min_le_left _ _))⟩,by simpa using hr.le⟩
  rintro ⟨x,y⟩ ⟨hx,hy,h'⟩
  change |x| ≤ M at hx
  obtain ⟨z,hz,hzm,hzx⟩ : ∃ z : ℝ, r ≤ |z| ∧ |z| ≤ M ∧ |x-z| ≤ r := by
    by_cases h : r ≤ |x|
    · exact ⟨x,h,hx,by simpa using hr.le⟩
    have hb := abs_lt.mp (lt_of_not_ge h)
    rcases le_total 0 x with hx'|hx'
    · exact ⟨r,by rw [abs_of_pos hr],by rwa [abs_of_pos hr],abs_le.mpr (by constructor <;> linarith)⟩
    · exact ⟨-r,by rw [abs_neg,abs_of_pos hr],by rwa [abs_neg,abs_of_pos hr],
        abs_le.mpr (by constructor <;> linarith)⟩
  have he : dip n z = 0 := by
    have hu := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hz
    exact min_eq_left (by linarith)
  refine ⟨(z,y),⟨hzm,hy,?_⟩,?_⟩
  · change y ≤ exp (dip n z)
    rwa [he]
  · simpa [Prod.dist_eq,Real.dist_eq,r] using hzx

theorem dip_hypo_limit {M : ℝ} (hm : 1 ≤ M) :
    Tendsto (fun n => hausdorffDist (expHypo (dip n) M) (expHypo 0 M)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => hausdorffDist_nonneg) (fun n => dip_hausdorff_bound n hm)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem dip_not_compact_open : ¬ Tendsto dip atTop (𝓝 0) := by
  intro h
  have ht := (continuous_eval_const (0:ℝ)).continuousAt.tendsto.comp h
  simp [Function.comp_def,dip] at ht

end
end StationaryHorizon
