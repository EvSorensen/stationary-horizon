import StationaryHorizon.GridCorner

namespace StationaryHorizon

abbrev GridTrail := List (ℕ × ℤ)
abbrev GridBoundary := ℕ → ℤ → Prop

def gridOrigin (n : ℕ) (_ : ℤ) := n = 0
def gridAxes (k : ℤ) (n : ℕ) (m : ℤ) := n = 0 ∨ m ≤ k

/-- Read a path backwards until the first boundary site. Its boundary
value is the prescribed height at that site, recentered by c. -/
inductive GridWalk (Y H : GridWeights) (B : GridBoundary) (c : ℝ) :
    ℕ → ℤ → GridTrail → ℝ → Prop
  | stop {n m} (hb : B n m) : GridWalk Y H B c n m [(n,m)] (H n m - c)
  | step {n m i j q w} (hb : ¬ B (n+1) m)
      (e : (i,j) = (n,m) ∨ (i,j) = (n+1,m-1)) (p : GridWalk Y H B c i j q w) :
      GridWalk Y H B c (n+1) m ((n+1,m)::q) (Y (n+1) m + w)

variable {Y H : GridWeights} {B : GridBoundary} {c w : ℝ} {q : GridTrail}
  {i n : ℕ} {m j : ℤ}

theorem grid_pred_le (H : GridWeights)
    (e : (i,j) = (n,m) ∨ (i,j) = (n+1,m-1)) :
    H i j ≤ max (H n m) (H (n+1) (m-1)) := by
  rcases e with e|e <;> cases e
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem GridWalk.bound (p : GridWalk Y H B c n m q w) (hr : GridRecursion Y H) :
    w + c ≤ H n m := by
  induction p with
  | stop => simp
  | @step n m i j q w hb e p ih =>
    rw [hr n m,add_assoc]
    exact add_le_add_right (ih.trans (grid_pred_le H e)) _

theorem GridWalk.prefix (p : GridWalk Y H B c i j q w) (hr : GridRecursion Y H)
    (e : (i,j) = (n,m) ∨ (i,j) = (n+1,m-1))
    (hw : Y (n+1) m + w + c = H (n+1) m) :
    w+c = H i j ∧ H i j = max (H n m) (H (n+1) (m-1)) := by
  rw [hr n m] at hw
  constructor <;> linarith only [hw,p.bound hr,grid_pred_le H e]

theorem grid_pred_unique
    (ht : H n m ≠ H (n+1) (m-1)) {a : ℕ} {b : ℤ}
    (e : (i,j) = (n,m) ∨ (i,j) = (n+1,m-1))
    (f : (a,b) = (n,m) ∨ (a,b) = (n+1,m-1))
    (he : H i j = H a b) : (i,j) = (a,b) := by
  rcases e with e|e <;> cases e <;> rcases f with f|f <;> cases f
  · rfl
  · exact (ht he).elim
  · exact (ht he.symm).elim
  · rfl

theorem GridWalk.unique (p : GridWalk Y H B c n m q w) (hr : GridRecursion Y H)
    (ht : ∀ n m, H n m ≠ H (n+1) (m-1)) (hw : w+c = H n m)
    {q' : GridTrail} {w' : ℝ} (p' : GridWalk Y H B c n m q' w')
    (hw' : w'+c = H n m) : q = q' := by
  induction p generalizing q' w' with
  | stop hb =>
    cases p' with
    | stop => rfl
    | step hb' => exact (hb' hb).elim
  | @step n m i j q w hb e p ih =>
    cases p' with
    | stop hb' => exact (hb hb').elim
    | @step _ _ a b l v _ f r =>
      obtain ⟨h₁,h₂⟩ := p.prefix hr e hw
      obtain ⟨h₃,h₄⟩ := r.prefix hr f hw'
      cases grid_pred_unique (ht n m) e f (h₂.trans h₄.symm)
      rw [ih h₁ r h₃]

end StationaryHorizon
