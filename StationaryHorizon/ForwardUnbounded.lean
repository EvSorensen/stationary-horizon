import StationaryHorizon.ArrivalPalm
import StationaryHorizon.ShiftJumps

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues PathLaws.Cadlag Filter Set
open scoped NNReal Topology

namespace StationaryHorizon

theorem bounded_record_null (a : ℝ) :
    restartLaw 0 {w | ∀ s : ℝ≥0, w s ≤ a} = 0 := by
  have hb : ∀ᵐ w ∂driverLaw 0, ¬ (∀ s : ℝ≥0, recordPath w s ≤ a) := by
    filter_upwards [driver_reaches (le_refl 0)] with w hw
    obtain ⟨s,hs⟩ := hw (a+1)
    intro h
    exact (lt_add_one a).not_ge (hs.trans ((le_recordValue w le_rfl).trans (h s)))
  have he : restartLaw 0 = (driverLaw 0).map recordPath :=
    (Measure.map_map recordPath_measurable (measurable_driftDriver 0)).symm
  have hc : IsClosed {w : WienerPath | ∀ s : ℝ≥0, w s ≤ a} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (continuous_eval_const _) continuous_const
  rw [he,Measure.map_apply recordPath_measurable hc.measurableSet]
  rw [ae_iff] at hb
  simpa only [not_not] using! hb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ → PinnedPath}

theorem HorizonLaws.forward_unbounded (h : HorizonLaws P G)
    (hm : ∀ t, Measurable (fun ω => G ω t))
    (hd : ∀ ω, IsCadlag (fun d => (G ω d).val)) :
    ∀ᵐ ω ∂P, ∀ d, (PositiveTimes (forwardJump (G ω) d)).Nonempty →
      ∀ a : ℝ, ∃ x : ℝ, a < jumpProfile (G ω) d x := by
  have hc (n : ℕ) : IsClosed {w : WienerPath | ∀ s : ℝ≥0, w s ≤ n} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_eval_const _) continuous_const
  have hs (n : ℕ) := h.no_null_marks hm hd (hc n).measurableSet (bounded_record_null n)
  have ha (n : ℕ) : ∀ᵐ ω ∂P, ¬ ∃ d, (PositiveTimes (forwardJump (G ω) d)).Nonempty ∧
      ∀ s : ℝ≥0, onsetMark (forwardJump (G ω) d) s ≤ n := by
    rw [ae_iff]
    simpa only [not_not] using! hs n
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  intro d hd' a
  let w := forwardJump (G ω) d
  obtain ⟨n,hn⟩ := exists_nat_gt (a-w (onset w))
  by_contra! hb
  apply hω n
  refine ⟨d,hd',fun s => ?_⟩
  change w (onset w+s) - w (onset w) ≤ n
  exact (sub_le_sub (show w (onset w+s) ≤ a from hb _) (le_refl (w (onset w)))).trans hn.le

end StationaryHorizon
