import StationaryHorizon.Multiline
import StationaryHorizon.QueueInverse

open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

abbrev Lines (n : ℕ) := Fin n → PinnedPath

variable {n : ℕ}

def dropFirst (p : Lines (n+1)) : Lines n := fun i => p i.succ
def dropLast (p : Lines (n+1)) : Lines n := fun i => p i.castSucc
def lastLine (p : Lines (n+1)) := p (Fin.last n)
def reverseLines (p : Lines n) : Lines n := fun i => reversePath (p i.rev)

def lastResidual : (n : ℕ) → PinnedPath → Lines n → PinnedPath
  | 0, b, _ => b
  | n+1, b, p => lastResidual n (queue (b,p 0)).1 (dropFirst p)

def sweep (w : PinnedPath × Lines n) : PinnedPath × Lines n :=
  (lastResidual n w.1 w.2,multiline n w.1 w.2)

/-- Last row of the triangular array, computed one column at a time. -/
def triangleLines : (n : ℕ) → Lines n → Lines n
  | 0, p => p
  | n+1, p => Fin.cases (lastResidual n (p 0) (dropFirst p))
      (triangleLines n (multiline n (p 0) (dropFirst p)))

theorem sweep_last (b : PinnedPath) (p : Lines (n+1)) :
    queue (lastResidual n b (dropLast p),lastLine p) =
      (lastResidual (n+1) b p,lastLine (multiline (n+1) b p)) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (queue (b,p 0)).1 (dropFirst p)

theorem multiline_dropLast (b : PinnedPath) (p : Lines (n+1)) :
    dropLast (multiline (n+1) b p) = multiline n b (dropLast p) := by
  induction n generalizing b with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (queue (b,p 0)).1 (dropFirst p)) i

theorem reverseLines_head (p : Lines (n+1)) :
    reverseLines p 0 = reversePath (lastLine p) := by simp [reverseLines,lastLine]

theorem reverseLines_tail (p : Lines (n+1)) :
    dropFirst (reverseLines p) = reverseLines (dropLast p) := by
  funext i
  simp only [reverseLines,dropFirst,dropLast,Fin.rev_succ]

theorem reverseLines_last (p : Lines (n+1)) :
    lastLine (reverseLines p) = reversePath (p 0) := by simp [reverseLines,lastLine]

theorem reverseLines_init (p : Lines (n+1)) :
    dropLast (reverseLines p) = reverseLines (dropFirst p) := by
  funext i
  simp only [reverseLines,dropFirst,dropLast,Fin.rev_castSucc]

theorem lines_ext {p q : Lines (n+1)}
    (hi : dropLast p = dropLast q) (hl : lastLine p = lastLine q) : p = q := by
  funext i
  exact Fin.lastCases (motive := fun j => p j = q j) hl (congrFun hi) i

theorem horizon_dropLast (p : Lines (n+1)) :
    dropLast (horizon (n+1) p) = horizon n (dropLast p) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (fun z => (queue (p 0,z)).2) (congrFun (ih (dropFirst p)) i)

end
end StationaryHorizon
