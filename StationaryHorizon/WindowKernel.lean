import Mathlib.Probability.Kernel.CompProdEqIff

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace StationaryHorizon

/-- Equality of the disintegrations on a sigma-finite base follows by
restricting both composition-products to each finite window. -/
theorem window_kernel_unique {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} [SFinite μ]
    {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (W : ℕ → Set X) (hf : ∀ n, μ (W n) ≠ ∞) (hu : ⋃ n, W n = univ)
    (hm : ∀ n, MeasurableSet (W n)) (he : μ ⊗ₘ K = μ ⊗ₘ L) :
    K =ᵐ[μ] L := by
  have h (n : ℕ) : K =ᵐ[μ.restrict (W n)] L := by
    have : IsFiniteMeasure (μ.restrict (W n)) := isFiniteMeasure_restrict.mpr (hf n)
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro S T hS hT
    rw [Measure.compProd_apply_prod hS hT,Measure.compProd_apply_prod hS hT,
      Measure.restrict_restrict hS,
      ← Measure.compProd_apply_prod (hS.inter (hm n)) hT,
      ← Measure.compProd_apply_prod (hS.inter (hm n)) hT,he]
  have h' := (ae_eq_restrict_iUnion_iff (μ := μ) W K L).mpr h
  rwa [hu,Measure.restrict_univ] at h'

end StationaryHorizon
