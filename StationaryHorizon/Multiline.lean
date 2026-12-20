module

public import StationaryHorizon.Interchange

@[expose] public section

/-! One step of the multi-line dynamics, with a fresh environment line B. -/

open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- Each queue passes its residual on to the next input. -/
def multiline : (n : ℕ) → PinnedPath → (Fin n → PinnedPath) → Fin n → PinnedPath
  | 0, _, p => p
  | n+1, B, p => Fin.cases (queue (B, p 0)).2
      (multiline n (queue (B, p 0)).1 (fun j => p j.succ))

theorem measurable_multiline (n : ℕ) :
    Measurable (fun q : PinnedPath × (Fin n → PinnedPath) => multiline n q.1 q.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have h : Measurable (fun q : PinnedPath × (Fin (n+1) → PinnedPath) =>
        queue (q.1, q.2 0)) :=
      measurable_queue.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => exact h.snd
    | succ i =>
      have ht : Measurable (fun p : Fin (n+1) → PinnedPath => fun j : Fin n => p j.succ) :=
        Measurable.of_eval fun j => measurable_pi_apply j.succ
      exact (measurable_pi_apply i).comp (ih.comp (h.fst.prodMk (ht.comp measurable_snd)))

/-- The right-nested transform intertwines the multiline update and simultaneous
departures through a common line. All prefix lengths are covered at once. -/
theorem intertwining {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {p : Fin n → PinnedPath} {B : PinnedPath}
    (ha : StrictMono a) (hb : ∀ i, b < a i)
    (hp : ∀ i, has_left_slope (p i) (a i)) (hB : has_left_slope B b) :
    horizon n (multiline n B p) = fun i => (queue (B, horizon n p i)).2 := by
  induction n generalizing B with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have ht : StrictMono (fun i : Fin n => a i.succ) :=
      fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)
    have hs := (queue_slopes hB (hp 0) (hb 0)).2.1
    have he := ih ht (fun i => hb i.succ) (fun i => hp i.succ) hs
    have hh := (horizon_order ht (fun i => hp i.succ)).1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      let q : Fin n → PinnedPath := fun j => p j.succ
      change (queue ((queue (B,p 0)).2, horizon n (multiline n (queue (B,p 0)).1 q) i)).2 =
        (queue (B, (queue (p 0, horizon n q i)).2)).2
      rw [he]
      exact interchange hB (hp 0) (hh i) (hb 0) (ha (Fin.succ_pos i))

end
end StationaryHorizon
