import StationaryHorizon.QueueSites
import StationaryHorizon.UniqueIntervalMax
import StationaryHorizon.Invariance

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real PathLaws PathLaws.Queues

namespace StationaryHorizon

abbrev LinePair := Fin 2 → PinnedPath

def BrownianInputs (μ : Fin 2 → Measure PinnedPath) (d : Fin 2 → ℝ) :=
  ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) 2 (2 * d i)

/-- The remaining Brownian record estimate, stated separately from
the landscape argument. -/
def RecordAvoidance : Prop :=
  ∀ (μ ν : Fin 2 → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (d : Fin 2 → ℝ), StrictMono d →
    BrownianInputs μ d → BrownianInputs ν d →
    ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi ν),
      NoTripleRecord (p.1 0) (p.1 1) (p.2 0) (p.2 1)

variable {μ ν : Fin 2 → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {d : Fin 2 → ℝ}

theorem BrownianInputs.two_lines (h : BrownianInputs μ d) (hd : StrictMono d) :
    ∀ᵐ p ∂Measure.pi μ, TwoLines (p 0) (p 1) (horizon 2 p 1) := by
  have hs (i : Fin 2) := (measurePreserving_eval μ i).quasiMeasurePreserving.ae
    (brownian_slope (h i))
  filter_upwards [hs 0,hs 1] with p hp hq
  have hx := (queue_slopes hp hq
    (mul_lt_mul_of_pos_left (hd (show 0 < (1:Fin 2) by decide)) two_pos)).1
  exact ⟨(p 0).val.continuous,(p 1).val.continuous,queue_tail hx,queue_phi hx⟩

theorem BrownianInputs.unique_sum (h : BrownianInputs ν d) (μ : Fin 2 → Measure PinnedPath)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi ν),
      UniqueIntervalMax ((p.1 0 : ℝ → ℝ) + (p.2 0 : ℝ → ℝ)) := by
  let P := (Measure.pi μ).prod (Measure.pi ν)
  let X := fun p : LinePair × LinePair => p.2 0
  let L := fun p : LinePair × LinePair => (p.1 0 : ℝ → ℝ)
  let m := 2 * d 0
  let B := fun p => (√2)⁻¹ • ((X p).val - linearDriftPath m)
  have hp : MeasurePreserving X P (ν 0) :=
    (measurePreserving_eval ν 0).comp measurePreserving_snd
  have hb : IsTwoSidedBrownianReal B P :=
    ((KPZHorizon.brownian_map_iff P X hp.measurable Subtype.val
      measurable_subtype_coe 2 m).mp (by rw [hp.map_eq]; exact h 0)).2
  have ml : Measurable (fun q : LinePair => (q 0 : ℝ → ℝ)) :=
    Measurable.of_eval fun x => (ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp (measurable_pi_apply _))
  have mb : Measurable (fun q : LinePair => fun x => (√2)⁻¹ * (q 0 x - m*x)) :=
    Measurable.of_eval fun x => measurable_const.mul
      (((measurable_pi_apply x).comp ml).sub measurable_const)
  have hi : IndepFun L (fun p x => B p x) P := indepFun_prod ml mb
  filter_upwards [unique_interval_max hb (ml.comp measurable_fst) (mb.comp measurable_snd) hi m]
    with p hu
  apply hu _ ((p.1 0).val.continuous.add (p.2 0).val.continuous)
  intro x
  change L p x + X p x = L p x + √2*((√2)⁻¹ * (X p x - m*x)) + m*x
  rw [mul_inv_cancel_left₀ (by positivity : √2 ≠ 0)]
  ring

end StationaryHorizon
