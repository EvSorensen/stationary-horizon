import StationaryHorizon.StitchRow
import Mathlib.Probability.Independence.InfinitePi

open PathLaws MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

local notation "Path" => C(ℝ, ℝ)

/-- Copy 0 supplies the initial path. Each subsequent copy supplies
the increments to the right of a new cut. -/
def stitchMany (a : ℕ → ℝ) : ℕ → (ℕ → Path) → Path
  | 0, w => w 0
  | i+1, w => stitchRow (a i) (stitchMany a i w) (w (i+1))

theorem measurable_stitchMany (a : ℕ → ℝ) (k : ℕ) : Measurable (stitchMany a k) := by
  induction k with
  | zero => exact measurable_pi_apply 0
  | succ k ih =>
    exact (measurable_stitchRow _).comp (ih.prodMk (measurable_pi_apply (k+1)))

private theorem stitchMany_congr (a : ℕ → ℝ) (k : ℕ) {u v : ℕ → Path}
    (h : ∀ j ≤ k, u j = v j) : stitchMany a k u = stitchMany a k v := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    rw [stitchMany,stitchMany,ih (fun j hj => h j (by omega)), h (k+1) le_rfl]

theorem stitchMany_increment (a : ℕ → ℝ) (k : ℕ) (w : ℕ → Path)
    {i : ℕ} (hi : i < k) {x y : ℝ} (hx : a i ≤ x) (hxy : x ≤ y)
    (hy : ∀ j > i, y ≤ a j) :
    stitchMany a k w y - stitchMany a k w x = w (i+1) y - w (i+1) x := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [stitchMany]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [stitchRow_left _ _ (hxy.trans (hy k h)) (hy k h)]
      exact ih h
    · exact stitchRow_right _ _ hx (hx.trans hxy)

theorem stitchMany_preserving {μ : Measure Path} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) (a : ℕ → ℝ) (k : ℕ) :
    MeasurePreserving (stitchMany a k) (Measure.infinitePi (fun _ : ℕ => μ)) μ := by
  induction k with
  | zero => exact measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  | succ k ih =>
    refine stitchRow_preserving hb (a k) ih
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (k+1)) ?_
    let S := Finset.range (k+1)
    let T : Finset ℕ := {k+1}
    have hd : Disjoint S T := by simp [S,T]
    have hi := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id)
      (fun _ => measurable_id)
    have hs := hi.indepFun_finset S T hd (fun j => measurable_pi_apply j)
    let pad (v : S → Path) (j : ℕ) := if h : j ∈ S then v ⟨j,h⟩ else 0
    have hm : Measurable pad := by
      apply Measurable.of_eval
      intro j
      by_cases h : j ∈ S
      · simp only [pad,dite_eq_left h]
        exact measurable_pi_apply _
      · simp only [pad,dite_eq_right h]
        exact measurable_const
    have he : (stitchMany a k ∘ pad) ∘ (fun w : ℕ → Path => fun j : S => w j.val) =
        stitchMany a k := by
      funext w
      apply stitchMany_congr
      intro j hj
      have h : j ∈ S := Finset.mem_range.mpr (by omega)
      simp [pad,h]
    rw [← he]
    exact hs.comp ((measurable_stitchMany a k).comp hm)
      (measurable_pi_apply (⟨k+1,Finset.mem_singleton_self _⟩ : T))

end
end StationaryHorizon
