import StationaryHorizon.Sweep

open PathLaws.Queues

namespace StationaryHorizon

noncomputable section

variable {n : ℕ}

def Recovers (p : Lines (n+1)) : Prop :=
  let q := reverseLines (triangleLines (n+1) p)
  sweep (q 0,dropFirst q) = (reversePath (lastLine p),reverseLines (triangleLines n (dropLast p)))

theorem recovers_one (p : Lines 1) : Recovers p := by
  apply Prod.ext
  · rfl
  · exact funext fun i => Fin.elim0 i

/-- Reverse one more column. The last queue of that column supplies the
one extra inverse needed after the smaller triangular array. -/
theorem recovers_step (p : Lines (n+2))
    (ih : Recovers (multiline (n+1) (p 0) (dropFirst p)))
    (hr : Reversible (lastResidual n (p 0) (dropLast (dropFirst p))) (lastLine p)) :
    Recovers p := by
  let b := p 0
  let q := dropFirst p
  let A := triangleLines (n+2) p
  let D := multiline (n+1) b q
  let U := reverseLines A
  let V := reverseLines (triangleLines (n+1) D)
  have hi : dropLast U = V := reverseLines_init A
  have hl : lastLine U = reversePath (lastResidual (n+1) b q) := reverseLines_last A
  have h₀ : U 0 = V 0 := congrFun hi 0
  have h₁ : dropLast (dropFirst U) = dropFirst V :=
    congrArg (fun w : Lines (n+1) => dropFirst w) hi
  have h₂ : lastLine (dropFirst U) = reversePath (lastResidual (n+1) b q) := hl
  have h₃ : sweep (V 0,dropFirst V) =
      (reversePath (lastLine D),reverseLines (triangleLines n (dropLast D))) := ih
  have h₄ : lastResidual n (V 0) (dropFirst V) = reversePath (lastLine D) := congrArg Prod.fst h₃
  have h₅ : multiline n (V 0) (dropFirst V) =
      reverseLines (triangleLines n (dropLast D)) := congrArg Prod.snd h₃
  have hx := sweep_last (U 0) (dropFirst U)
  rw [h₀,h₁,h₂,h₄] at hx
  change Reversible (lastResidual n b (dropLast q)) (lastLine q) at hr
  unfold Reversible at hr
  rw [sweep_last] at hr
  have he := hx.symm.trans hr
  change sweep (U 0,dropFirst U) = _
  rw [h₀]
  apply Prod.ext
  · have hfst := congrArg Prod.fst he
    exact hfst
  · change multiline (n+1) (V 0) (dropFirst U) =
      reverseLines (triangleLines (n+1) (dropLast p))
    apply lines_ext
    · rw [multiline_dropLast,h₁,h₅,reverseLines_init]
      unfold D
      rw [multiline_dropLast]
      rfl
    · rw [reverseLines_last]
      exact congrArg Prod.snd he

end
end StationaryHorizon
