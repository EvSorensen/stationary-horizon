import StationaryHorizon.SpatialMesh
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace StationaryHorizon

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ → ℝ}

omit [MeasurableSpace Ω] in
theorem cellCost_indicator (F : Ω → ℝ → ℝ) (x δ : ℝ) (hδ : 0 < δ) :
    (fun ω => cellCost (F ω) x δ) =
      {ω | F ω (x-δ) ≠ F ω (x+2*δ)}.indicator (fun _ => ENNReal.ofReal (Real.sqrt δ)) := by
  funext ω
  rw [cellCost_eq _ _ _ hδ.le]
  by_cases he : F ω (x-δ) = F ω (x+2*δ) <;> simp [he,indicator]

theorem mesh_measurable (hm : ∀ t, Measurable (fun ω => F ω t)) (j : ℝ) (n : ℕ) :
    Measurable (fun ω => ∑ i, cellCost (F ω) (meshPoint j n i) (meshWidth n)) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  rw [cellCost_indicator _ _ _ (meshWidth_pos n)]
  exact measurable_const.indicator (measurableSet_eq_fun (hm _) (hm _)).compl

theorem cellCost_mean (hm : ∀ t, Measurable (fun ω => F ω t)) {C : ℝ}
    (hc : ∀ x δ : ℝ, 0 < δ → P {ω | F ω (x-δ) ≠ F ω (x+2*δ)} ≤
      ENNReal.ofReal (C * Real.sqrt δ)) (x δ : ℝ) (hδ : 0 < δ) :
    (∫⁻ ω, cellCost (F ω) x δ ∂P) ≤ ENNReal.ofReal (C*δ) := by
  have hs : MeasurableSet {ω | F ω (x-δ) ≠ F ω (x+2*δ)} :=
    (measurableSet_eq_fun (hm (x-δ)) (hm (x+2*δ))).compl
  rw [cellCost_indicator _ _ _ hδ,lintegral_indicator hs,lintegral_const,Measure.restrict_apply
    MeasurableSet.univ,univ_inter,mul_comm]
  refine le_trans (b := ENNReal.ofReal (C * Real.sqrt δ) * ENNReal.ofReal (Real.sqrt δ)) ?_ ?_
  · gcongr
    exact hc x δ hδ
  rw [← ENNReal.ofReal_mul' (Real.sqrt_nonneg _),mul_assoc,Real.mul_self_sqrt hδ.le]

theorem mesh_mean (hm : ∀ t, Measurable (fun ω => F ω t)) {C : ℝ}
    (hc : ∀ x δ : ℝ, 0 < δ → P {ω | F ω (x-δ) ≠ F ω (x+2*δ)} ≤
      ENNReal.ofReal (C * Real.sqrt δ)) (j : ℝ) (n : ℕ) :
    (∫⁻ ω, ∑ i, cellCost (F ω) (meshPoint j n i) (meshWidth n) ∂P) ≤ ENNReal.ofReal C := by
  have hδ := meshWidth_pos n
  rw [lintegral_finsetSum _ (fun i _ => ?_)]
  · refine (Finset.sum_le_sum fun i _ => cellCost_mean hm hc (meshPoint j n i) _ hδ).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold meshWidth
    push_cast
    field_simp
  · rw [cellCost_indicator _ _ _ hδ]
    exact measurable_const.indicator (measurableSet_eq_fun (hm _) (hm _)).compl

theorem mesh_finite (hm : ∀ t, Measurable (fun ω => F ω t)) {C : ℝ}
    (hc : ∀ x δ : ℝ, 0 < δ → P {ω | F ω (x-δ) ≠ F ω (x+2*δ)} ≤
      ENNReal.ofReal (C * Real.sqrt δ)) (j : ℝ) :
    ∀ᵐ ω ∂P, liminf (fun n => ∑ i, cellCost (F ω) (meshPoint j n i) (meshWidth n)) atTop < ∞ := by
  have ht := mesh_measurable hm j
  refine ae_lt_top (Measurable.liminf ht) (ne_of_lt ?_)
  exact (lintegral_liminf_le ht).trans_lt
    ((liminf_le_of_frequently_le' (.of_forall (mesh_mean hm hc j))).trans_lt ENNReal.ofReal_lt_top)

end
end StationaryHorizon
