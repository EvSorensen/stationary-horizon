module

public import StationaryHorizon.Positive
public import StationaryHorizon.Normalize
public import StationaryHorizon.Pinned
public import KPZHorizon.Inputs.BurkeCut

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace StationaryHorizon

/-- Sorensen, Theorem 2.2.2. Here d is the common variance per unit time.
The law is joint on continuous paths, and the independence holds at each cut. -/
theorem brownian_burke {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B Z : Ω → PinnedPath} {d a b : ℝ}
    (hab : a < b)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P d a)
    (hZ : is_two_sided_brownian_with_drift (fun ω => (Z ω).1) P d b)
    (hi : IndepFun B Z P) : Burke P B Z := by
  refine burke_of_unit ?_ hab hB hZ hi
  intro a' b' hab' B' Z' hB' hZ' hi'
  exact burke_of_positive
    (fun β => KPZHorizon.burke_product_law_provider P β a' b' hab' B' Z' hB' hZ' hi')
    (fun β => KPZHorizon.BurkeCut.cut_independence P β a' b' hab' B' Z' hB' hZ' hi')

end StationaryHorizon
