module

public import StationaryHorizon.Horizon
public import Mathlib.Probability.IdentDistribIndep

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace StationaryHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The first input is independent of the entire tuple of remaining lines. -/
theorem independent_tail {n : ℕ} {p : Fin (n+1) → Ω → PinnedPath}
    (hm : ∀ i, AEMeasurable (p i) P) (hi : iIndepFun p P) :
    IndepFun (p 0) (fun ω (i : Fin n) => p i.succ ω) P := by
  let S : Finset (Fin (n+1)) := {0}
  let T : Finset (Fin (n+1)) := Finset.univ.erase 0
  have hst : Disjoint S T := by simp [S, T]
  have h := hi.indepFun_finset₀ S T hst hm
  let e (i : Fin n) : T := ⟨i.succ, by simp [T]⟩
  exact h.comp (measurable_pi_apply (⟨0, by simp [S]⟩ : S))
    (Measurable.of_eval fun i => measurable_pi_apply (e i))

/-- Pairwise Burke identities for independent inputs imply that each coordinate
of the right-nested transform has the same path law as its own input. -/
theorem horizon_marginal [IsProbabilityMeasure P] {n : ℕ} {p : Fin n → Ω → PinnedPath}
    (hm : ∀ i, AEMeasurable (p i) P) (hi : iIndepFun p P)
    (hb : ∀ i j, i < j → Burke P (p i) (p j)) (i : Fin n) :
    IdentDistrib (fun ω => horizon n (fun j => p j ω) i) (p i) P P := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact IdentDistrib.refl (hm 0)
    | succ i =>
      have ht := ih (p := fun i => p i.succ) (fun i => hm i.succ)
        (hi.precomp (Fin.succ_injective n))
        (fun i j h => hb _ _ (Fin.succ_lt_succ_iff.mpr h)) i
      have htail := (independent_tail hm hi).comp measurable_id
        ((measurable_pi_apply i).comp (measurable_horizon n))
      have hj := (IdentDistrib.refl (hm 0)).prodMk ht htail
        (hi.indepFun (Fin.succ_pos i).ne)
      exact ((hj.comp measurable_queue).trans (hb 0 i.succ (Fin.succ_pos i)).pinned_law).comp
        measurable_snd

end StationaryHorizon

