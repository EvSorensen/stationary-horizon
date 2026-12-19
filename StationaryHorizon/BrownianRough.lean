import StationaryHorizon.BoundedSlopes
import StationaryHorizon.GaussianInterval

open MeasureTheory ProbabilityTheory Set Real PathLaws Filter
open scoped Topology

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ,ℝ)} {L : Ω → ℝ → ℝ}

/-- Each increment must fit into an interval of order h, while its
standard deviation is of order √h. This works for any deterministic shift. -/
theorem shifted_brownian_rough (h : IsTwoSidedBrownianReal B P)
    (k : ℝ → ℝ) (x : ℝ) (m N : ℕ) :
    ∀ᵐ ω ∂P, ¬ BoundedSlopes (fun z => k z + B ω z) x m N := by
  let A := {ω | BoundedSlopes (fun z => k z + B ω z) x m N}
  have hb : ∀ᶠ n in atTop, P.real A ≤ 2*(m:ℝ)*√(testStep n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    let u := testStep n
    have hu := testStep_pos n
    have hh := brownian_short_interval h x (k x - k (x+u)) hu
      (show 0 ≤ (m:ℝ)*u from mul_nonneg (by positivity) hu.le)
    refine (measureReal_mono ?_).trans (hh.trans_eq ?_)
    · intro ω hω
      have he := hω n hn
      change |B ω (x+u) - B ω x - (k x - k (x+u))| ≤ (m:ℝ)*u
      rw [show B ω (x+u) - B ω x - (k x - k (x+u)) =
        k (x+u) + B ω (x+u) - (k x + B ω x) by ring]
      exact he
    · apply (div_eq_iff (by positivity : √(testStep n) ≠ 0)).mpr
      rw [mul_assoc (2*(m:ℝ)),Real.mul_self_sqrt hu.le]
      exact (mul_assoc _ _ _).symm
  have ht : Tendsto (fun n => 2*(m:ℝ)*√(testStep n)) atTop (𝓝 0) := by
    simpa using testStep_limit.sqrt.const_mul (2*(m:ℝ))
  have hz : P.real A = 0 := le_antisymm (ge_of_tendsto ht hb) measureReal_nonneg
  rw [ae_iff]
  simpa only [not_not] using ((measureReal_eq_zero_iff (measure_ne_top P A)).mp hz)

theorem independent_brownian_rough (h : IsTwoSidedBrownianReal B P)
    (ml : Measurable L) (mb : Measurable (fun ω x => B ω x))
    (hi : IndepFun L (fun ω x => B ω x) P) (x : ℝ) (m N : ℕ) :
    ∀ᵐ ω ∂P, ¬ BoundedSlopes (fun z => L ω z + B ω z) x m N := by
  let p := fun w : (ℝ → ℝ) × (ℝ → ℝ) => ¬ BoundedSlopes (fun z => w.1 z + w.2 z) x m N
  have hp : MeasurableSet {w | p w} :=
    (measurable_boundedSlopes (F := fun w : (ℝ → ℝ) × (ℝ → ℝ) => fun z => w.1 z + w.2 z)
      (X := fun _ => x) (fun u => ((measurable_pi_apply _).comp measurable_fst).add
        ((measurable_pi_apply _).comp measurable_snd)) m N).compl
  apply ae_of_ae_map (ml.prodMk mb).aemeasurable (p := p)
  rw [hi.map_prod_eq_prod_map_map ml.aemeasurable mb.aemeasurable,
    Measure.ae_prod_iff_ae_ae hp]
  filter_upwards with k
  have hk : MeasurableSet {w | p (k,w)} :=
    hp.preimage ((measurable_const (a := k)).prodMk measurable_id)
  exact (ae_map_iff mb.aemeasurable hk).mpr (shifted_brownian_rough h k x m N)

end StationaryHorizon
