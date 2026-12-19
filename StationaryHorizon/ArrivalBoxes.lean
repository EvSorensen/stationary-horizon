import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open Set MeasurableSpace

namespace StationaryHorizon

def directionCells : Set (Set ℝ) := {S | ∃ a b, a < b ∧ Ioc a b = S}

def arrivalBoxes := image2 (· ×ˢ ·) (range (Iio : ℝ → Set ℝ)) directionCells

theorem directionCells_pi : IsPiSystem directionCells := by
  rintro _ ⟨a,b,_,rfl⟩ _ ⟨c,d,_,rfl⟩ h
  rw [Ioc_inter_Ioc] at h ⊢
  exact ⟨_,_,nonempty_Ioc.mp h,rfl⟩

theorem arrivalBoxes_pi : IsPiSystem arrivalBoxes :=
  isPiSystem_Iio.prod directionCells_pi

theorem arrivalBoxes_generate :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom arrivalBoxes := by
  have h₁ : IsCountablySpanning (range (Iio : ℝ → Set ℝ)) := by
    refine ⟨fun n => Iio (n:ℝ),fun n => mem_range_self _,eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn⟩
  have h₂ : IsCountablySpanning directionCells := by
    refine ⟨fun n => Ioc (-(n+1:ℝ)) (n+1),fun n => ⟨_,_,by linarith,rfl⟩,
      eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    obtain ⟨hl,hr⟩ := abs_lt.mp hn
    exact mem_iUnion.mpr ⟨n,by constructor <;> linarith⟩
  exact (generateFrom_eq_prod (borel_eq_generateFrom_Iio ℝ).symm
    (borel_eq_generateFrom_Ioc ℝ).symm h₁ h₂).symm

end StationaryHorizon
