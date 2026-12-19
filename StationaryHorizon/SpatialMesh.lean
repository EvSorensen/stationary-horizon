import StationaryHorizon.GridCover
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace StationaryHorizon

noncomputable section

def meshWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem meshWidth_pos (n : ℕ) : 0 < meshWidth n := by unfold meshWidth; positivity

def meshPoint (j : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ := j + (i.val:ℝ) * meshWidth n

def activeCell (f : ℝ → ℝ) (x δ : ℝ) : Set ℝ :=
  if f (x-δ) = f (x+2*δ) then ∅ else Icc x (x+δ)

theorem mesh_cover (j : ℝ) (n : ℕ) (f : ℝ → ℝ) (hm : Monotone f) :
    {x | ∀ ε > 0, f (x-ε) < f (x+ε)} ∩ Icc j (j+1) ⊆
      ⋃ i, activeCell f (meshPoint j n i) (meshWidth n) := by
  rintro x ⟨hv,hx,hy⟩
  let δ : ℝ≥0 := ⟨meshWidth n,(meshWidth_pos n).le⟩
  have he : gridStart δ (n+1) = 2 := by
    change 1 + ((n+1:ℕ):ℝ) * (1 / ((n:ℝ)+1)) = 2
    rw [Nat.cast_add,Nat.cast_one,mul_one_div,div_self (by positivity)]
    norm_num
  obtain ⟨i,hi,hk⟩ := grid_cover (δ := δ) (x := 1+(x-j)) (Nat.succ_pos n)
    (by rw [he]; constructor <;> linarith)
  change 1 + (i.val:ℝ) * meshWidth n ≤ _ at hi
  change _ ≤ 1 + (i.val:ℝ) * meshWidth n + meshWidth n at hk
  have ha : meshPoint j n i ≤ x := by unfold meshPoint; linarith
  have hb : x ≤ meshPoint j n i + meshWidth n := by unfold meshPoint; linarith
  have hh : f (meshPoint j n i - meshWidth n) < f (meshPoint j n i + 2 * meshWidth n) :=
    lt_of_le_of_lt (hm (sub_le_sub ha (le_refl (meshWidth n))))
      ((hv _ (meshWidth_pos n)).trans_le (hm (by linarith)))
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [activeCell,ite_eq_right hh.ne]
  exact ⟨ha,hb⟩

theorem activeCell_diam (f : ℝ → ℝ) (x δ : ℝ) :
    ediam (activeCell f x δ) ≤ ENNReal.ofReal δ := by
  unfold activeCell
  split
  · simp
  · rw [Real.ediam_Icc,add_sub_cancel_left]

def cellCost (f : ℝ → ℝ) (x δ : ℝ) : ℝ≥0∞ :=
  ediam (activeCell f x δ) ^ (1/2:ℝ)

theorem cellCost_eq (f : ℝ → ℝ) (x δ : ℝ) (hδ : 0 ≤ δ) :
    cellCost f x δ =
      if f (x-δ) = f (x+2*δ) then 0 else ENNReal.ofReal (Real.sqrt δ) := by
  unfold cellCost activeCell
  split
  · rw [ediam_empty,ENNReal.zero_rpow_of_pos (by norm_num)]
  · rw [Real.ediam_Icc,add_sub_cancel_left,Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

theorem variation_measure_bound (j : ℝ) (f : ℝ → ℝ) (hm : Monotone f) :
    Measure.hausdorffMeasure (1/2) ({x | ∀ ε > 0, f (x-ε) < f (x+ε)} ∩ Icc j (j+1)) ≤
      liminf (fun n => ∑ i, cellCost f (meshPoint j n i) (meshWidth n)) atTop := by
  have ht : Tendsto (fun n => ENNReal.ofReal (meshWidth n)) atTop (𝓝 0) := by
    simpa only [meshWidth,ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact Measure.hausdorffMeasure_le_liminf_sum (1/2) _ _ ht
    (fun n i => activeCell f (meshPoint j n i) (meshWidth n))
    (.of_forall fun _ _ => activeCell_diam _ _ _) (.of_forall fun n => mesh_cover j n f hm)

end
end StationaryHorizon
