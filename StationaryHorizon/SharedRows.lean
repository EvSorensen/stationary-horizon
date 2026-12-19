import StationaryHorizon.RowArray
import StationaryHorizon.StitchMany

open PathLaws MeasureTheory ProbabilityTheory

namespace StationaryHorizon

noncomputable section

/-- On physical row j, separate successive windows halfway between
their centers. DOV labels that row by the negative time index. -/
def rowCut (n σ : ℝ) (j : ℤ) (i : ℕ) : ℝ := -(j:ℝ)/n + σ*((i:ℝ)+1/2)

def sharedRows (k : ℕ) (n σ : ℝ) (ω : RowArray) : RowEnvironment :=
  fun j => stitchMany (rowCut n σ j) k (ω j)

theorem sharedRows_preserving {μ : Measure C(ℝ,ℝ)} [IsProbabilityMeasure μ]
    (hb : IsTwoSidedBrownianReal id μ) (k : ℕ) (n σ : ℝ) :
    MeasurePreserving (sharedRows k n σ) (arrayLaw μ) (rowLaw μ) :=
  array_row_map (f := fun j => stitchMany (rowCut n σ j) k)
    (fun _ => stitchMany_preserving hb _ _)

theorem sharedRows_agree {k : ℕ} (i : Fin k) (n : ℝ) {σ : ℝ} (hσ : 0 < σ) (ω : RowArray) :
    StripAgreement (sharedRows k n σ ω) (arrayColumn (i.val+1) ω) n σ (i.val+1) := by
  intro j x y hxy hx hy
  obtain ⟨hx,_⟩ := abs_le.mp hx
  obtain ⟨_,hy⟩ := abs_le.mp hy
  have hL := (le_div_iff₀ hσ).mp
    (show (i.val:ℝ)+1-3/8 ≤ (x-(j:ℝ)/n)/σ by linarith)
  have hR := (div_le_iff₀ hσ).mp
    (show (y-(j:ℝ)/n)/σ ≤ (i.val:ℝ)+1+3/8 by linarith)
  refine stitchMany_increment (rowCut n σ (-j)) k (ω (-j)) i.isLt ?_ hxy ?_
  · rw [rowCut, Int.cast_neg, neg_neg]
    linarith only [hσ,hL]
  · intro m hm
    have h : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [rowCut, Int.cast_neg, neg_neg]
    linarith only [hσ,hR,mul_le_mul_of_nonneg_left h hσ.le]

end
end StationaryHorizon
