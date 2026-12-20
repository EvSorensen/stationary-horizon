module

public import StationaryHorizon.Graph
public import StationaryHorizon.Independence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

/-- The upstream past is anchored at the cut, whereas the dissertation
uses increments ending there. Negate both coordinates after taking limits. -/
theorem transfer_cut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B Z : Ω → PinnedPath}
    {β : ℕ → PositiveTemperature} (hβ : Tendsto (fun n => (β n).1) atTop atTop)
    {R D : ℕ → Ω → PinnedPath} {Q : ℕ → Ω → C(ℝ, ℝ)}
    (hg : ∀ n, ∀ᵐ ω ∂P, is_r (β n) (B ω) (Z ω) (R n ω) ∧
      is_d (β n) (B ω) (Z ω) (D n ω) ∧ is_q (β n) (B ω) (Z ω) (Q n ω))
    (hm : ∀ n, AEMeasurable (R n) P ∧ AEMeasurable (D n) P ∧ AEMeasurable (Q n) P)
    (y : ℝ)
    (hi : ∀ n, IndepFun
      (fun ω (x : Set.Iic y) => (R n ω x - R n ω y, D n ω x - D n ω y))
      (fun ω (t : Set.Ici y) => Q n ω t) P) :
    IndepFun
      (fun ω (x : Set.Iic y) => (increment (departure (Z ω) (B ω)) x y,
        increment (residual (Z ω) (B ω)) x y))
      (fun ω (t : Set.Ici y) => workload (Z ω) (B ω) t) P := by
  have ht := (ae_all_iff.mpr hg).mono fun ω hω =>
    graph_limit (B := B ω) (Z := Z ω) (R := fun n => R n ω)
      (D := fun n => D n ω) (Q := fun n => Q n ω) hβ hω
  have h : IndepFun
      (fun ω (x : Set.Iic y) =>
        (residual (Z ω) (B ω) x - residual (Z ω) (B ω) y,
         departure (Z ω) (B ω) x - departure (Z ω) (B ω) y))
      (fun ω (t : Set.Ici y) => workload (Z ω) (B ω) t) P := by
    refine independent_process_limit ?_ ?_ hi ?_ ?_
    · intro n x
      have ev (t : ℝ) : Measurable (fun p : PinnedPath => p t) :=
        (ContinuousMap.measurable_eval t).comp measurable_subtype_coe
      obtain ⟨hr, hd, _⟩ := hm n
      exact (((ev x).comp_aemeasurable hr).sub ((ev y).comp_aemeasurable hr)).prodMk
        (((ev x).comp_aemeasurable hd).sub ((ev y).comp_aemeasurable hd))
    · exact fun n t => (ContinuousMap.measurable_eval t.val).comp_aemeasurable (hm n).2.2
    · filter_upwards [ht] with ω hω
      intro x
      have he : Continuous (fun p : (ℝ → ℝ) × (ℝ → ℝ) =>
          (p.1 x - p.1 y, p.2 x - p.2 y)) := by fun_prop
      exact (he.tendsto _).comp hω.1
    · exact ht.mono fun ω hω t => tendsto_pi_nhds.mp hω.2 t.val
  have hm' : Measurable (fun p : Set.Iic y → ℝ × ℝ => fun x => (-(p x).2, -(p x).1)) :=
    Measurable.of_eval fun x => (measurable_pi_apply x).snd.neg.prodMk
      (measurable_pi_apply x).fst.neg
  simpa only [Function.comp_def, id_eq, neg_sub, increment] using h.comp hm' measurable_id

end StationaryHorizon
