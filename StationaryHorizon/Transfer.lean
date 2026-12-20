module

public import StationaryHorizon.Graph
public import StationaryHorizon.Law

@[expose] public section

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues
open scoped Topology

namespace StationaryHorizon

noncomputable section

/-- Keep the outputs together so all finite-dimensional laws are joint. -/
def pairPath (p : PinnedPath × PinnedPath) : C(ℝ, ℝ × ℝ) :=
  ⟨fun t => (p.1 t, p.2 t), p.1.1.continuous.prodMk p.2.1.continuous⟩

theorem measurable_pairPath : Measurable pairPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp
    (measurable_subtype_coe.comp measurable_fst)).prodMk
    ((ContinuousMap.measurable_eval t).comp (measurable_subtype_coe.comp measurable_snd))

/-- Extend the queue output by zero outside its natural domain. The graph
hypotheses ensure this extension is irrelevant almost surely. -/
def outputPath (B Z : PinnedPath) : C(ℝ, ℝ × ℝ) := by
  classical
  exact if h : queue_domain B Z then
    let hc := workload_continuous (Z := Z) (B := B)
      (Z.1.continuous.sub B.1.continuous) (queue_tail h)
    ⟨fun t => (residual Z B t, departure Z B t),
      ((B.1.continuous.add continuous_const).sub hc).prodMk
        ((Z.1.continuous.add hc).sub continuous_const)⟩
  else 0

theorem outputPath_apply {B Z : PinnedPath} (h : queue_domain B Z) (t : ℝ) :
    outputPath B Z t = (residual Z B t, departure Z B t) := by
  unfold outputPath
  rw [dite_eq_left h]
  rfl

/-- Transfer the full joint law. The sequence of graph realizations may use
different null sets. This statement does not require any Brownian hypotheses. -/
theorem transfer_product_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B Z : Ω → PinnedPath}
    {β : ℕ → PositiveTemperature} (hβ : Tendsto (fun n => (β n).1) atTop atTop)
    {R D : ℕ → Ω → PinnedPath} {Q : ℕ → Ω → C(ℝ, ℝ)}
    (hg : ∀ n, ∀ᵐ ω ∂P, is_r (β n) (B ω) (Z ω) (R n ω) ∧
      is_d (β n) (B ω) (Z ω) (D n ω) ∧ is_q (β n) (B ω) (Z ω) (Q n ω))
    (hl : ∀ n, IdentDistrib (fun ω => (R n ω, D n ω)) (fun ω => (B ω, Z ω)) P P) :
    IdentDistrib (fun ω => outputPath (B ω) (Z ω)) (fun ω => pairPath (B ω, Z ω)) P P := by
  refine path_law_limit (fun n => (hl n).comp measurable_pairPath) ?_
  filter_upwards [ae_all_iff.mpr hg] with ω hω
  intro t
  have hd : queue_domain (B ω) (Z ω) := by
    obtain ⟨p, hp, _⟩ := (hω 0).1
    have h := p.2.1
    rw [hp] at h
    exact h
  have ht := (graph_limit (B := B ω) (Z := Z ω) (R := fun n => R n ω)
    (D := fun n => D n ω) (Q := fun n => Q n ω) hβ hω).1
  rw [outputPath_apply hd]
  have he : Continuous (fun p : (ℝ → ℝ) × (ℝ → ℝ) => (p.1 t, p.2 t)) :=
    ((continuous_apply t).comp continuous_fst).prodMk ((continuous_apply t).comp continuous_snd)
  exact (he.tendsto _).comp ht

end
end StationaryHorizon

