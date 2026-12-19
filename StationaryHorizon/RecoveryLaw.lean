import StationaryHorizon.BrownianPair
import StationaryHorizon.ReverseTriangle

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ} {v : ℝ}

theorem recover_ae {μ : Fin (n+1) → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    {a : Fin (n+1) → ℝ} (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) v (a i)) :
    ∀ᵐ p ∂Measure.pi μ, Recovers p := by
  induction n with
  | zero => exact .of_forall recovers_one
  | succ n ih =>
    let ν := fun i : Fin (n+1) => μ i.succ
    let ρ := fun i : Fin (n+1) => μ i.castSucc
    have hs := (multiline_preserving (n+1) (μ 0) ν
      (fun i => (brownian_pair (ha (Fin.succ_pos i)) (hμ 0) (hμ i.succ)).1)).comp (split_lines μ)
    have ht := ih (μ := ν) (a := fun i => a i.succ)
      (fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)) (fun i => hμ i.succ)
    have hf : MeasurePreserving (fun p : Lines (n+1) => triangleLines (n+1) p 0)
        (Measure.pi ρ) (μ 0) :=
      (measurePreserving_eval ρ 0).comp (triangle_preserving ρ
        (fun i j h => (brownian_pair (ha (Fin.castSucc_lt_castSucc_iff.mpr h))
          (hμ i.castSucc) (hμ j.castSucc)).1))
    have hp := (hf.prod (MeasurePreserving.id (μ (Fin.last (n+1))))).comp
      (measurePreserving_swap.comp (split_last μ))
    have hr := (brownian_pair (ha (Fin.succ_pos (Fin.last n))) (hμ 0)
      (hμ (Fin.last (n+1)))).2
    filter_upwards [hs.quasiMeasurePreserving.ae ht,hp.quasiMeasurePreserving.ae hr] with p hw hy
    exact recovers_step p hw hy

def reverseMeasures (μ : Fin n → Measure PinnedPath) :=
  fun i : Fin n => (μ i.rev).map reversePath

instance (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    IsProbabilityMeasure (reverseMeasures μ i) :=
  (Measure.isProbabilityMeasure_map_iff measurable_reversePath.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure (μ i.rev)))

theorem reverseLines_preserving (μ : Fin n → Measure PinnedPath)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving reverseLines (Measure.pi μ) (Measure.pi (reverseMeasures μ)) := by
  have hp := (measurePreserving_piCongrLeft μ (Fin.revPerm (n := n))).symm
  have hq : MeasurePreserving (fun p : Lines n => fun i => p i.rev) (Measure.pi μ)
      (Measure.pi fun i : Fin n => μ i.rev) := by
    convert hp using 1
    · funext p i
      rfl
    · rfl
  exact (measurePreserving_pi (fun i : Fin n => μ i.rev) (reverseMeasures μ)
    (f := fun _ => reversePath) (fun _ => ⟨measurable_reversePath,rfl⟩)).comp hq

end
end StationaryHorizon
