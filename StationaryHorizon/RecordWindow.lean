import StationaryHorizon.GridCover
import StationaryHorizon.GridCut
import StationaryHorizon.CellTrial

open Set MeasureTheory Real
open scoped NNReal

namespace StationaryHorizon

noncomputable section

def WindowRecord (a b c k : ℝ → ℝ) : Prop :=
  ∃ x ∈ Icc (1:ℝ) 2, (∀ y ∈ Icc 0 x, b y - a y ≤ b x - a x ∧ b y + k y ≤ b x + k x) ∧
    (∀ y ∈ Icc x 3, a y + c y ≤ a x + c x)

def recordWindow (j : Bool) : Set FourPaths :=
  {p | WindowRecord p.1.1 p.1.2 p.2.1 (pickLine (α := C(ℝ,ℝ)) j p.2)}

theorem grid_trial {p : FourPaths} {j : Bool} {n : ℕ} {δ : ℝ≥0} (hn : (n:ℝ)*δ = 1)
    (hp : p ∈ recordWindow j) :
    ∃ i : Fin n, gridCut (gridStart δ i) δ p ∈ cellTrial n j := by
  obtain ⟨x,hx,hl,hr⟩ := hp
  obtain ⟨i,t,he⟩ := grid_location hn hx
  refine ⟨i,t,?_⟩
  intro v hv
  obtain ⟨hy,hz⟩ := grid_sides hn he hv
  obtain ⟨h₁,h₂⟩ := hl _ hy
  have h₃ := hr _ hz
  rw [he] at h₁ h₂ h₃
  have hq : 0 ≤ (√(δ:ℝ))⁻¹ := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ hq
  have h₅ := mul_le_mul_of_nonneg_left h₂ hq
  have h₆ := mul_le_mul_of_nonneg_left h₃ hq
  have hsel (f : C(ℝ,ℝ) → WienerPath) :
      pickLine j (f p.2.1,f p.2.2) = f (pickLine j p.2) := by cases j <;> rfl
  change (scaledCut (gridStart δ i) δ p.1.1).1 v - (scaledCut (gridStart δ i) δ p.1.2).1 v ≤
      (scaledCut (gridStart δ i) δ p.1.2).2 t - (scaledCut (gridStart δ i) δ p.1.1).2 t ∧
    -(scaledCut (gridStart δ i) δ p.1.2).1 v - pickLine j
      ((scaledCut (gridStart δ i) δ p.2.1).1,(scaledCut (gridStart δ i) δ p.2.2).1) v ≤
      (scaledCut (gridStart δ i) δ p.1.2).2 t + pickLine j ((scaledCut (gridStart δ i) δ p.2.1).2,(scaledCut (gridStart δ i) δ p.2.2).2) t ∧
    (scaledCut (gridStart δ i) δ p.1.1).2 (1+v) + (scaledCut (gridStart δ i) δ p.2.1).2 (1+v) ≤
      (scaledCut (gridStart δ i) δ p.1.1).2 t + (scaledCut (gridStart δ i) δ p.2.1).2 t
  rw [hsel (fun w => (scaledCut (gridStart δ i) δ w).1),
    hsel (fun w => (scaledCut (gridStart δ i) δ w).2)]
  simp only [scaledCut_left,scaledCut_right]
  exact ⟨by linarith only [h₄],by linarith only [h₅],by linarith only [h₆]⟩

end
end StationaryHorizon
