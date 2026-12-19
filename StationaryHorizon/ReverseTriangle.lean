import StationaryHorizon.Recover

open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ}

theorem multiline_slopes {p : Lines n} {a : Fin n → ℝ} {B : PinnedPath} {b : ℝ}
    (hB : has_left_slope B b) (hp : ∀ i, has_left_slope (p i) (a i)) (hb : ∀ i, b < a i) :
    ∀ i, has_left_slope (multiline n B p i) (a i) := by
  induction n generalizing B with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨_,hr,hd⟩ := queue_slopes hB (hp 0) (hb 0)
    intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i =>
      exact ih (p := dropFirst p) (a := fun j => a j.succ) hr
        (fun j => hp j.succ) (fun j => hb j.succ) i

theorem horizon_tail {p : Lines (n+1)} {a : Fin (n+1) → ℝ}
    (ha : StrictMono a) (hp : ∀ i, has_left_slope (p i) (a i)) :
    dropFirst (horizon (n+1) p) = horizon n (multiline n (p 0) (dropFirst p)) := by
  exact (intertwining (p := dropFirst p) (a := fun i => a i.succ)
    (fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)) (fun i => ha (Fin.succ_pos i))
    (fun i => hp i.succ) (hp 0)).symm

theorem triangle_last {p : Lines (n+1)} {a : Fin (n+1) → ℝ}
    (ha : StrictMono a) (hp : ∀ i, has_left_slope (p i) (a i)) :
    lastLine (triangleLines (n+1) p) = lastLine (horizon (n+1) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := multiline (n+1) (p 0) (dropFirst p)
    have hd : ∀ i, has_left_slope (D i) (a i.succ) :=
      multiline_slopes (p := dropFirst p) (a := fun j => a j.succ)
        (hp 0) (fun i => hp i.succ) (fun i => ha (Fin.succ_pos i))
    change lastLine (triangleLines (n+1) D) = lastLine (dropFirst (horizon (n+2) p))
    rw [horizon_tail ha hp]
    exact ih (a := fun j => a j.succ) (fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)) hd

/-- The reverse horizon identity for one more row, obtained from the
inverse column identity and the two intertwining identities. -/
theorem reverse_triangle_step {p : Lines (n+1)} {a b : Fin (n+1) → ℝ}
    (ha : StrictMono a) (hp : ∀ i, has_left_slope (p i) (a i))
    (hb : StrictMono b)
    (hq : ∀ i, has_left_slope (reverseLines (triangleLines (n+1) p) i) (b i))
    (hr : Recovers p)
    (ih : horizon n (reverseLines (triangleLines n (dropLast p))) =
      reverseLines (horizon n (dropLast p))) :
    horizon (n+1) (reverseLines (triangleLines (n+1) p)) =
      reverseLines (horizon (n+1) p) := by
  let q := reverseLines (triangleLines (n+1) p)
  have he : multiline n (q 0) (dropFirst q) = reverseLines (triangleLines n (dropLast p)) :=
    congrArg Prod.snd hr
  funext i
  cases i using Fin.cases with
  | zero =>
    change reverseLines (triangleLines (n+1) p) 0 = _
    rw [reverseLines_head,reverseLines_head,triangle_last ha hp]
  | succ i =>
    change dropFirst (horizon (n+1) q) i = dropFirst (reverseLines (horizon (n+1) p)) i
    rw [horizon_tail (p := q) hb hq,he,ih,reverseLines_tail,horizon_dropLast]

end
end StationaryHorizon
