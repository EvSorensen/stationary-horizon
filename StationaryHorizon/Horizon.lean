module

public import StationaryHorizon.Order

@[expose] public section

/-! The right-nested queue transform Φⁿ from Appendix D. -/

open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- Index zero has the lowest drift. Add the lowest line to all the outputs
from the remaining lines, as in the recursive definition preceding D.1. -/
def horizon : (n : ℕ) → (Fin n → PinnedPath) → Fin n → PinnedPath
  | 0, p => p
  | n + 1, p => Fin.cases (p 0)
      (fun i => (queue (p 0, horizon n (fun j => p j.succ) i)).2)

theorem measurable_horizon (n : ℕ) : Measurable (horizon n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_pi_apply 0
    | succ i =>
      have ht : Measurable (fun p : Fin (n+1) → PinnedPath => fun j : Fin n => p j.succ) :=
        Measurable.of_eval fun j => measurable_pi_apply j.succ
      exact (measurable_queue.comp ((measurable_pi_apply 0).prodMk
        ((measurable_pi_apply i).comp (ih.comp ht)))).snd

theorem queue_phi {B Z : PinnedPath} (h : queue_domain B Z) (t : ℝ) :
    (queue (B,Z)).2 t = B t + pastMax ((Z : ℝ → ℝ) - B) t -
      pastMax ((Z : ℝ → ℝ) - B) 0 := by
  have he : (queue (B,Z)).2 t = departure Z B t := congrArg Prod.snd (queue_apply h t)
  have hc : Continuous ((Z : ℝ → ℝ) - (B : ℝ → ℝ)) := Z.1.continuous.sub B.1.continuous
  rw [he, departure, workload_eq hc (queue_tail h), workload_eq hc (queue_tail h), B.2, Z.2]
  ring

/-- Strictly increasing left slopes are unchanged, and every pair of outputs
is ordered by increments. In particular every recursive queue is admissible. -/
theorem horizon_order {n : ℕ} {p : Fin n → PinnedPath} {a : Fin n → ℝ}
    (ha : StrictMono a) (hp : ∀ i, has_left_slope (p i) (a i)) :
    (∀ i, has_left_slope (horizon n p i) (a i)) ∧
    ∀ i j, i < j → increment_le (horizon n p i) (horizon n p j) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let q := horizon n (fun i => p i.succ)
    obtain ⟨hs, ho⟩ := ih (a := fun i => a i.succ) (p := fun i => p i.succ)
      (fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)) (fun i => hp i.succ)
    have hq (i : Fin n) : queue_domain (p 0) (q i) ∧
        has_left_slope (queue (p 0, q i)).1 (a 0) ∧
        has_left_slope (queue (p 0, q i)).2 (a i.succ) :=
      queue_slopes (hp 0) (hs i) (ha (Fin.succ_pos i))
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact hp 0
      | succ i => exact (hq i).2.2
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero i hij)
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          change increment_le (p 0) (queue (p 0, q j)).2
          have he : ((queue (p 0, q j)).2 : ℝ → ℝ) = departure (q j) (p 0) :=
            funext fun t => congrArg Prod.snd (queue_apply (hq j).1 t)
          rw [he]
          exact departure_increment ((q j).1.continuous.sub (p 0).1.continuous) (queue_tail (hq j).1)
        | succ i =>
          exact departure_order (hq i).1 (hq j).1 (ho i j (Fin.succ_lt_succ_iff.mp hij))

end
end StationaryHorizon
