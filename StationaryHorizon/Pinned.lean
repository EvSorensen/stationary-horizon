module

public import StationaryHorizon.Scaling
public import PathLaws.Queues.Basic

@[expose] public section

/-! A total measurable queue operator returning two pinned paths. -/

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- Take limits of measurable finite-temperature evaluations on the good domain. -/
theorem measurable_output_on_domain :
    Measurable (fun p : QueueDomain => outputPath p.1.1 p.1.2) := by
  let β : ℕ → PositiveTemperature := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have ht : Tendsto (fun n => (β n).1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose Q D R hg _ hD hR using fun n => queue_maps_measurable_provider (β n)
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  refine measurable_of_tendsto_metrizable (f := fun n p => pairPath (R n p, D n p) t)
    (fun n => (ContinuousMap.measurable_eval t).comp
      (measurable_pairPath.comp ((hR n).prodMk (hD n)))) (tendsto_pi_nhds.mpr ?_)
  intro p
  have hl := (graph_limit (B := p.1.1) (Z := p.1.2) (R := fun n => R n p)
    (D := fun n => D n p) (Q := fun n => Q n p) ht
    (fun n => ⟨(hg n p).2.2, (hg n p).2.1, (hg n p).1⟩)).1
  have he : Continuous (fun q : (ℝ → ℝ) × (ℝ → ℝ) => (q.1 t, q.2 t)) :=
    ((continuous_apply t).comp continuous_fst).prodMk ((continuous_apply t).comp continuous_snd)
  rw [outputPath_apply p.2]
  exact (he.tendsto _).comp hl

theorem measurable_outputPath :
    Measurable (fun p : PinnedPath × PinnedPath => outputPath p.1 p.2) := by
  classical
  have h := measurable_output_on_domain.dite
    (measurable_const (a := (0 : C(ℝ, ℝ × ℝ)))) measurableSet_queue_domain_provider
  convert h using 1
  funext p
  by_cases hd : queue_domain p.1 p.2
  · split <;> first | rfl | contradiction
  · simp [outputPath, hd]

/-- Split and pin at zero. This is a left inverse to the joint path encoding. -/
def splitPath (p : C(ℝ, ℝ × ℝ)) : PinnedPath × PinnedPath :=
  (⟨⟨fun t => (p t).1 - (p 0).1, p.continuous.fst.sub continuous_const⟩, sub_self _⟩,
   ⟨⟨fun t => (p t).2 - (p 0).2, p.continuous.snd.sub continuous_const⟩, sub_self _⟩)

theorem measurable_splitPath : Measurable splitPath := by
  unfold splitPath
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval t).fst.sub (ContinuousMap.measurable_eval 0).fst
  · apply Measurable.subtype_mk
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval t).snd.sub (ContinuousMap.measurable_eval 0).snd

@[simp] theorem split_pair (p : PinnedPath × PinnedPath) : splitPath (pairPath p) = p := by
  apply Prod.ext <;> apply Subtype.ext <;> ext t
  · change p.1.1 t - p.1.1 0 = p.1.1 t
    rw [p.1.2, sub_zero]
  · change p.2.1 t - p.2.1 0 = p.2.1 t
    rw [p.2.2, sub_zero]

def queue (p : PinnedPath × PinnedPath) := splitPath (outputPath p.1 p.2)

theorem measurable_queue : Measurable queue :=
  measurable_splitPath.comp measurable_outputPath

theorem queue_apply {B Z : PinnedPath} (h : queue_domain B Z) (t : ℝ) :
    ((queue (B, Z)).1 t, (queue (B, Z)).2 t) = (residual Z B t, departure Z B t) := by
  change ((outputPath B Z t).1 - (outputPath B Z 0).1,
    (outputPath B Z t).2 - (outputPath B Z 0).2) = _
  rw [outputPath_apply h, outputPath_apply h]
  simp [residual, departure, B.2, Z.2]

theorem Burke.pinned_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Z : Ω → PinnedPath} (h : Burke P B Z) :
    IdentDistrib (fun ω => queue (B ω, Z ω)) (fun ω => (B ω, Z ω)) P P := by
  simpa only [Function.comp_def, split_pair, queue] using h.law.comp measurable_splitPath

end
end StationaryHorizon

