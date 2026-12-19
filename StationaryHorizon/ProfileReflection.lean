import StationaryHorizon.RecoveryLaw

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ} {v : ℝ} {μ : Fin n → Measure PinnedPath} [∀ i, IsProbabilityMeasure (μ i)]
    {a : Fin n → ℝ}

theorem reverse_triangle_ae (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) v (a i)) :
    ∀ᵐ p ∂Measure.pi μ, horizon n (reverseLines (triangleLines n p)) =
      reverseLines (horizon n p) := by
  induction n with
  | zero => exact .of_forall fun _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    let b := fun i : Fin (n+1) => -a i.rev
    let ρ := reverseMeasures μ
    have hb : StrictMono b := fun _ _ h => neg_lt_neg (ha (Fin.rev_lt_rev.mpr h))
    have hρ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (ρ i) v (b i) :=
      fun i => brownian_reverse_measure (hμ i.rev)
    have ht := (reverseLines_preserving μ).comp (triangle_preserving μ
      (fun i j h => (brownian_pair (ha h) (hμ i) (hμ j)).1))
    have h₁ := ae_all_iff.mpr fun i =>
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae (brownian_slope (hμ i))
    have h₂ := ae_all_iff.mpr fun i =>
      (measurePreserving_eval ρ i).quasiMeasurePreserving.ae (brownian_slope (hρ i))
    have hinit := ih (μ := fun i : Fin n => μ i.castSucc) (a := fun i => a i.castSucc)
      (fun _ _ h => ha (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun i => hμ i.castSucc)
    have hi : MeasurePreserving dropLast (Measure.pi μ)
        (Measure.pi fun i : Fin n => μ i.castSucc) := measurePreserving_snd.comp (split_last μ)
    filter_upwards [h₁,ht.quasiMeasurePreserving.ae h₂,recover_ae ha hμ,
      hi.quasiMeasurePreserving.ae hinit] with p hp hq hr hprev
    exact reverse_triangle_step ha hp hb hq hr hprev

/-- Reflection invariance of a finite stationary horizon. Both the
spatial argument and the ordering of the drift parameters are reversed. -/
theorem profile_reflection (ha : StrictMono a)
    (hμ : ∀ i, is_two_sided_brownian_with_drift Subtype.val (μ i) v (a i)) :
    MeasurePreserving reverseLines (profileLaw μ) (profileLaw (reverseMeasures μ)) := by
  have ht := (reverseLines_preserving μ).comp (triangle_preserving μ
    (fun i j h => (brownian_pair (ha h) (hμ i) (hμ j)).1))
  have hm := (reverseLines_preserving μ).measurable
  refine ⟨hm,?_⟩
  unfold profileLaw
  rw [Measure.map_map hm (measurable_horizon n),← ht.map_eq,
    Measure.map_map (measurable_horizon n) ht.measurable]
  apply Measure.map_congr
  filter_upwards [reverse_triangle_ae ha hμ] with p hp
  exact hp.symm

end
end StationaryHorizon
