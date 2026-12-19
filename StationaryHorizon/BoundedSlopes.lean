import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

open Set Filter MeasureTheory
open scoped Topology

namespace StationaryHorizon

noncomputable section

def testStep (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem testStep_pos (n : ℕ) : 0 < testStep n := by unfold testStep; positivity

theorem testStep_limit : Tendsto testStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def BoundedSlopes (F : ℝ → ℝ) (x : ℝ) (m N : ℕ) :=
  ∀ n : ℕ, N ≤ n → |F (x + testStep n) - F x| ≤ (m:ℝ) * testStep n

theorem boundedSlopes_of_diff {F : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ F x) :
    ∃ m N : ℕ, BoundedSlopes F x m N := by
  obtain ⟨m,hm⟩ := exists_nat_gt |deriv F x|
  have ht : Tendsto testStep atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨testStep_limit,.of_forall testStep_pos⟩
  have he := (hd.hasDerivAt.tendsto_slope_zero_right.comp ht).abs.eventually (gt_mem_nhds hm)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨m,N,fun n hn => ?_⟩
  have hh : |(testStep n)⁻¹ * (F (x + testStep n) - F x)| < (m:ℝ) := hN n hn
  rw [abs_mul,abs_inv,abs_of_pos (testStep_pos n),inv_mul_eq_div] at hh
  exact ((div_lt_iff₀ (testStep_pos n)).mp hh).le

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_boundedSlopes {F : Ω → ℝ → ℝ} {X : Ω → ℝ}
    (h : ∀ u : ℝ, Measurable (fun ω => F ω (X ω + u))) (m N : ℕ) :
    MeasurableSet {ω | BoundedSlopes (F ω) (X ω) m N} := by
  have h₀ : Measurable (fun ω => F ω (X ω)) := by simpa using h 0
  simp only [BoundedSlopes,ofPred_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp ((h (testStep n)).sub h₀)) measurable_const

/-- Move the almost sure failure of bounded slopes at each fixed point
to a single event ruling out every interval of monotonicity. -/
theorem rough_intervals {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ → ℝ}
    (hc : ∀ ω, Continuous (F ω)) (hm : ∀ x, Measurable (fun ω => F ω x))
    (hr : ∀ (x : ℝ) (m N : ℕ), ∀ᵐ ω ∂P, ¬ BoundedSlopes (F ω) x m N) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, a < b → ¬ AntitoneOn (F ω) (Ioo a b) := by
  have h₂ : Measurable (fun p : ℝ × Ω => F p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x ω => F ω x) hc hm
  have he (m N : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, ¬ BoundedSlopes (F ω) x m N := by
    apply (Measure.ae_ae_comm (p := fun x ω => ¬ BoundedSlopes (F ω) x m N) ?_).mp
    · exact .of_forall fun x => hr x m N
    · exact (measurable_boundedSlopes (F := fun w : ℝ × Ω => F w.2) (X := Prod.fst)
        (fun u => h₂.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)) m N).compl
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (he m)] with ω hw
  intro a b hab ha
  have hu : MonotoneOn (fun x => -F ω x) (Ioo a b) :=
    fun _ hx _ hy hxy => neg_le_neg (ha hx hy hxy)
  have hd := hu.ae_differentiableWithinAt_of_mem
  have hn := ae_all_iff.mpr fun m => ae_all_iff.mpr (hw m)
  obtain ⟨x,hx,hdx,hnx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo a b) ≠ 0 by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)) (ae_restrict_of_ae (hd.and hn))
  have hf : DifferentiableAt ℝ (F ω) x := by
    simpa using ((hdx hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).neg
  obtain ⟨m,N,hb⟩ := boundedSlopes_of_diff hf
  exact hnx m N hb

end
end StationaryHorizon
