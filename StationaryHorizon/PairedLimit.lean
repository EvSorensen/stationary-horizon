import StationaryHorizon.LeftMatch
import StationaryHorizon.JumpTails
import StationaryHorizon.ArrivalIntensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal Topology

namespace StationaryHorizon

theorem backward_nonempty {g : ℝ → PinnedPath} {d : ℝ}
    (h : Tendsto (jumpProfile g d) atBot atBot) :
    (PositiveTimes (backwardJump g d)).Nonempty := by
  obtain ⟨x,hx,hv⟩ := ((eventually_lt_atBot (0:ℝ)).and
    (h.eventually (eventually_lt_atBot 0))).exists
  have hn := neg_pos.mpr hx
  refine ⟨⟨-x,hn.le⟩,hn,?_⟩
  change 0 < -jumpProfile g d (- -x)
  rw [neg_neg]
  exact neg_pos.mpr hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath} {t : ℝ≥0} {A B : Set WienerPath} {a b : ℝ}

theorem HorizonLaws.paired_converge (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hB : MarkTest B) (hA : MarkTest A) :
    ∀ᵐ ω ∂P, Tendsto (fun n => pairGrid (G ω) t B A n a b) atTop
      (𝓝 (pairedArrivals (G ω) (pairBox t a b B A))) := by
  obtain ⟨k,hk⟩ := hA.window
  have ht' : (0:ℝ) < t := ht
  filter_upwards [h.all_window_steps hm hd,h.all_jump_counts hm hd,h.order hd,
    h.all_jump_witnesses hm hd,h.jump_tails hm hd] with ω hs hf ho hw htail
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
  have hh (d : ℝ) (hj : d ∈ Ioc a b ∩ incrementJumps (G ω) 0 t) :
      (PositiveTimes (backwardJump (G ω) d)).Nonempty := by
    have hp := ((forwardJump_onset (hd ω) ho d ht).mpr hj.2).1
    exact backward_nonempty ((htail d).2 ((htail d).1.mp hp)).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fine_cells_match k hfin hs,left_marks_match hB hfin hh hs] with n hn hl
  have he := fun u v hau huv hvb hlen =>
    And.intro (hn u v hau huv hvb hlen) (hl u v hau huv hvb hlen)
  exact (pairGrid_exact (hd ω) ho ht hc hB.measurable hA.measurable hk n hab he).symm

theorem HorizonLaws.mean_paired_converge (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val))
    (ht : 0 < t) (hab : a < b) (hB : MarkTest B) (hA : MarkTest A) :
    Tendsto (fun n => ∫⁻ ω, pairGrid (G ω) t B A n a b ∂P) atTop
      (𝓝 (∫⁻ ω, pairedArrivals (G ω) (pairBox t a b B A) ∂P)) := by
  refine tendsto_lintegral_of_dominated_convergence
    (fun ω => totalChanges (directionIncrement G 0 t ω) a b)
    (fun n => measurable_pairGrid hm t hB.measurable hA.measurable n a b)
    (fun n => .of_forall fun ω => ?_) ?_ (h.paired_converge hm hd ht hab hB hA)
  · have he : directionIncrement G 0 t ω = fun d => G ω d t := by
      funext d
      rw [directionIncrement,(G ω d).2,sub_zero]
    change pairGrid (G ω) t B A n a b ≤ totalChanges (directionIncrement G 0 t ω) a b
    rw [he]
    exact (pairGrid_le _ _ _ _ _ _ _).trans ((markGrid_le _ _ _ _ _ _).trans (le_iSup (fun j =>
      (gridChanges (fun d => G ω d t) j a b : ℝ≥0∞)) n))
  · rw [h.expected_changes hm hd (show (0:ℝ) < t from ht) hab]
    exact ENNReal.ofReal_ne_top

end StationaryHorizon
