module

public import StationaryHorizon.Environment
public import StationaryHorizon.Law

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

variable {n : ℕ}

/-- Bundle finitely many pinned profiles as one continuous function on
the disjoint union of copies of the spatial line. -/
def joinPaths (p : Fin n → PinnedPath) : C(Fin n × ℝ, ℝ) where
  toFun t := p t.1 t.2
  continuous_toFun := by
    have hc : Continuous (fun i => (p i).val) := continuous_of_discreteTopology
    exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

theorem joint_path_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {U V : Ω → Fin n → PinnedPath}
    (h : ∀ (m : ℕ) (i : Fin m → Fin n) (x : Fin m → ℝ),
      IdentDistrib (fun ω j => U ω (i j) (x j)) (fun ω j => V ω (i j) (x j)) P P) :
    IdentDistrib U V P P := by
  have hs (t : Fin n × ℝ) : IdentDistrib (fun ω => joinPaths (U ω) t)
      (fun ω => joinPaths (V ω) t) P P :=
    (h 1 (fun _ => t.1) (fun _ => t.2)).comp (measurable_pi_apply 0)
  have hl : IdentDistrib (joinPaths ∘ U) (joinPaths ∘ V) P P :=
    PathLaws.identDistrib_continuous_of_fin_eval
      (PathLaws.aemeasurable_continuousMap_of_eval fun t => (hs t).aemeasurable_fst)
      (PathLaws.aemeasurable_continuousMap_of_eval fun t => (hs t).aemeasurable_snd)
      (fun m t => h m (fun j => (t j).1) (fun j => (t j).2))
  let split (f : C(Fin n × ℝ, ℝ)) (i : Fin n) :=
    pinPath ⟨fun x => f (i,x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hm : Measurable split := by
    have hm' (i : Fin n) : Measurable (fun f : C(Fin n × ℝ, ℝ) =>
        (⟨fun x => f (i,x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(ℝ, ℝ))) :=
      ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (i,x)
    exact Measurable.of_eval fun i => measurable_pinPath.comp (hm' i)
  have he (p : Fin n → PinnedPath) : split (joinPaths p) = p :=
    funext fun i => Subtype.ext (pinPath_eq (p i).2)
  simpa only [Function.comp_def, he] using hl.comp hm

end StationaryHorizon
