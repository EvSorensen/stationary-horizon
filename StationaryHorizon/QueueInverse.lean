import StationaryHorizon.SpaceReflection

open Set Filter PathLaws.Queues

namespace StationaryHorizon

noncomputable section

/-- At the first future crossing of the old record, the reflected
gap attains its maximum. -/
theorem reverse_record {f : ℝ → ℝ} (hf : Continuous f) (ht : Tendsto f atBot atBot)
    (hu : ∀ a, ∃ y, a < f y) (c t : ℝ) :
    pastMax (fun x => f (-x) - 2*pastMax f (-x) + c) t = c - pastMax f (-t) := by
  have hle (x : ℝ) : f x ≤ pastMax f x :=
    le_csSup (past_bdd hf ht x) ⟨x,mem_Iic.mpr le_rfl,rfl⟩
  obtain ⟨y,hy⟩ := hu (pastMax f (-t))
  obtain ⟨z,hz,he,hm⟩ := record_crossing hf ht (hy.trans_le (hle y))
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨-z,neg_le.mpr hz.1,?_⟩
    dsimp only
    rw [neg_neg,he,hm]
    ring
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    linarith only [hle (-x),pastMax_mono hf ht (neg_le_neg (show x ≤ t from hx))]

def Reversible (B Z : PinnedPath) : Prop :=
  queue (reversePath (queue (B,Z)).2,reversePath (queue (B,Z)).1) = (reversePath Z,reversePath B)

theorem queue_inverse {B Z : PinnedPath} (h : queue_domain B Z)
    (hr : queue_domain (reversePath Z) (reversePath B))
    (ho : queue_domain (reversePath (queue (B,Z)).2) (reversePath (queue (B,Z)).1)) :
    Reversible B Z := by
  let f := (Z : ℝ → ℝ) - B
  let D := reversePath (queue (B,Z)).2
  let R := reversePath (queue (B,Z)).1
  have hu (a : ℝ) : ∃ y, a < f y := by
    obtain ⟨x,hx⟩ := ((queue_tail hr).eventually (eventually_lt_atBot (-a))).exists
    change B (-x) - Z (-x) < -a at hx
    exact ⟨-x,show a < Z (-x) - B (-x) by linarith⟩
  have he : (R : ℝ → ℝ) - D = fun x => f (-x) - 2*pastMax f (-x) + 2*pastMax f 0 := by
    funext x
    change (queue (B,Z)).1 (-x) - (queue (B,Z)).2 (-x) = _
    rw [queue_phi h,queue_residual h]
    simp only [f,Pi.sub_apply]
    ring
  have hm (x : ℝ) : pastMax ((R : ℝ → ℝ)-D) x = 2*pastMax f 0 - pastMax f (-x) := by
    rw [he]
    exact reverse_record (Z.val.continuous.sub B.val.continuous) (queue_tail h) hu _ _
  change queue_domain D R at ho
  unfold Reversible
  apply Prod.ext
  · apply Subtype.ext
    ext x
    change (queue (D,R)).1 x = Z (-x)
    rw [queue_residual ho,hm,hm,neg_zero]
    change (queue (B,Z)).1 (-x) - _ + _ = _
    rw [queue_residual h]
    unfold f
    ring
  · apply Subtype.ext
    ext x
    change (queue (D,R)).2 x = B (-x)
    rw [queue_phi ho,hm,hm,neg_zero]
    change (queue (B,Z)).2 (-x) + _ - _ = _
    rw [queue_phi h]
    unfold f
    ring

end
end StationaryHorizon
