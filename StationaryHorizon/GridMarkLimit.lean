import StationaryHorizon.FineCells
import StationaryHorizon.ArrivalIntensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {A : Set WienerPath} {a b : ℝ}

theorem HorizonLaws.marks_converge (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hA : MarkTest A) :
    ∀ᵐ ω ∂P, Tendsto (fun n => markGrid (G ω) t A n a b) atTop
      (𝓝 (markedArrivals (G ω) (markedBox t a b A))) := by
  obtain ⟨k,hk⟩ := hA.window
  have ht' : (0:ℝ) < t := ht
  filter_upwards [h.all_window_steps hm hd,h.all_jump_counts hm hd,h.order hd,
    h.all_jump_witnesses hm hd] with ω hs hf ho hw
  have hfin : (Ioc a b ∩ incrementJumps (G ω) 0 t).Finite :=
    ((hf 0 t ht').1 a b).subset (inter_subset_inter Ioc_subset_Icc_self (Subset.refl _))
  have hc : ChangeWitness (G ω) t := by
    intro u v huv he
    have hh := ho u v huv.le 0 t ht'.le
    rw [(G ω u).2,(G ω v).2,sub_zero,sub_zero] at hh
    obtain ⟨ξ,hξ,hj⟩ := hw u v huv 0 t ht' (by
      rw [(G ω u).2,(G ω v).2,sub_zero,sub_zero]
      exact hh.lt_of_ne he)
    exact ⟨ξ,hξ,hj⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fine_cells_match k hfin hs] with n hn
  exact (grid_exact_of_match (hd ω) ho ht hc hA.measurable hk n hab hn).symm

theorem HorizonLaws.mean_marks_converge (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hA : MarkTest A) :
    Tendsto (fun n => ∫⁻ ω, markGrid (G ω) t A n a b ∂P) atTop
      (𝓝 (∫⁻ ω, markedArrivals (G ω) (markedBox t a b A) ∂P)) := by
  refine tendsto_lintegral_of_dominated_convergence
    (fun ω => totalChanges (directionIncrement G 0 t ω) a b)
    (fun n => measurable_markGrid hm t hA.measurable n a b)
    (fun n => .of_forall fun ω => ?_) ?_ (h.marks_converge hm hd ht hab hA)
  · have he : directionIncrement G 0 t ω = fun d => G ω d t := by
      funext d
      rw [directionIncrement,(G ω d).2,sub_zero]
    change markGrid (G ω) t A n a b ≤ totalChanges (directionIncrement G 0 t ω) a b
    rw [he]
    exact (markGrid_le _ _ _ _ _ _).trans (le_iSup (fun j =>
      (gridChanges (fun d => G ω d t) j a b : ℝ≥0∞)) n)
  · rw [h.expected_changes hm hd (show (0:ℝ) < t from ht) hab]
    exact ENNReal.ofReal_ne_top

end StationaryHorizon
