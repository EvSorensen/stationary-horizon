module

public import StationaryHorizon.Invariance
public import StationaryHorizon.BLPP

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ}

/-- Chronological updates, peeling off the last line for induction. -/
def runLines : (k : ℕ) → ((Fin k → PinnedPath) × (Fin n → PinnedPath)) → Fin n → PinnedPath
  | 0, p => p.2
  | k+1, p => update (p.1 (Fin.last k), runLines k (fun j => p.1 j.castSucc, p.2))

theorem runLines_preserving {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    {ν : Measure (Fin n → PinnedPath)} [IsProbabilityMeasure ν]
    (h : MeasurePreserving update (ρ.prod ν) ν) (k : ℕ) :
    MeasurePreserving (runLines k) ((Measure.pi (fun _ : Fin k => ρ)).prod ν) ν := by
  induction k with
  | zero => exact measurePreserving_snd
  | succ k ih =>
    let τ := Measure.pi (fun _ : Fin k => ρ)
    have hs : MeasurePreserving
        (fun p : Fin (k+1) → PinnedPath => (p (Fin.last k), fun i : Fin k => p i.castSucc))
        (Measure.pi (fun _ : Fin (k+1) => ρ)) (ρ.prod τ) := by
      have hr (p : Fin (k+1) → PinnedPath) :
          (Fin.last k).removeNth p = fun i : Fin k => p i.castSucc :=
        funext fun i => congrArg p (Fin.succAbove_last_apply i)
      simpa only [τ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_symm_mk, hr] using
        measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ρ) (Fin.last k)
    exact h.comp (((MeasurePreserving.id ρ).prod ih).comp
      ((measurePreserving_prodAssoc ρ τ ν).comp (hs.prod (MeasurePreserving.id ν))))

theorem runLines_profile (B : ℕ → PinnedPath) (p : Fin n → PinnedPath) (k : ℕ) (i : Fin n) :
    runLines k (fun j => B j.val, p) i = profile B (p i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (queue (B k, runLines k (fun j => B j.val, p) i)).2 = _
    rw [ih]
    rfl

/-- Fresh independent environment lines preserve the profile law at every layer. -/
theorem runLines_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure PinnedPath} [IsProbabilityMeasure ρ]
    {ν : Measure (Fin n → PinnedPath)} [IsProbabilityMeasure ν]
    (h : MeasurePreserving update (ρ.prod ν) ν)
    {B : ℕ → Ω → PinnedPath} {G : Ω → Fin n → PinnedPath}
    (hB : ∀ j, HasLaw (B j) ρ P) (hG : HasLaw G ν P)
    (hi : iIndepFun B P) (hg : IndepFun (fun ω j => B j ω) G P) (k : ℕ) :
    HasLaw (fun ω => runLines k (fun j => B j.val ω, G ω)) ν P := by
  let X : Ω → Fin k → PinnedPath := fun ω j => B j.val ω
  have hX : HasLaw X (Measure.pi (fun _ : Fin k => ρ)) P := by
    refine ⟨AEMeasurable.of_eval fun j => (hB j.val).aemeasurable, ?_⟩
    have h' := (hi.precomp (Fin.val_injective (n := k))).map_fun_eq_pi_map
      (fun j : Fin k => (hB j.val).aemeasurable)
    simpa only [X, fun j => (hB j).map_eq] using h'
  have hInd : IndepFun X G P :=
    hg.comp (Measurable.of_eval fun j : Fin k => measurable_pi_apply j.val) measurable_id
  have hpair : HasLaw (fun ω => (X ω, G ω)) ((Measure.pi (fun _ : Fin k => ρ)).prod ν) P := by
    refine ⟨hX.aemeasurable.prodMk hG.aemeasurable, ?_⟩
    rw [hInd.map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable, hX.map_eq, hG.map_eq]
  exact (runLines_preserving h k).hasLaw.comp hpair

end
end StationaryHorizon
