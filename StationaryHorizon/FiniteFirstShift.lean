import StationaryHorizon.FirstShift

open MeasureTheory ProbabilityTheory PathLaws Set
open scoped NNReal ENNReal

namespace StationaryHorizon

/-- The first hitting time is allowed to be infinite. On its finite
part the future Wiener increments still have the original law. -/
theorem firstShift_finite (α a : ℝ) {B : Set ℝ≥0} (hb : MeasurableSet B)
    {E : Set WienerPath} (he : MeasurableSet E) :
    wiener (finiteHit α a B ∩ firstShift α a ⁻¹' E) =
      wiener (finiteHit α a B) * wiener E := by
  let S := fun n : ℕ => finiteHit α a (Iic n ∩ B)
  have hs : Monotone S := fun _ _ h _ hw =>
    ⟨hw.1,mem_Iic.mpr ((mem_Iic.mp hw.2.1).trans (Nat.cast_le.mpr h)),hw.2.2⟩
  have ht : Monotone (fun n => S n ∩ firstShift α a ⁻¹' E) := fun _ _ h =>
    fun _ hp => ⟨hs h hp.1,hp.2⟩
  have hu : finiteHit α a B = ⋃ n, S n := by
    ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨hw,ht'⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (barrierTime (driftDriver α w) a)
      exact ⟨n,hw,hn,ht'⟩
    exact fun ⟨_,hw,_,ht'⟩ => ⟨hw,ht'⟩
  rw [hu,iUnion_inter,ht.measure_iUnion,hs.measure_iUnion,mul_comm _ (wiener E),ENNReal.mul_iSup]
  exact iSup_congr fun n => (firstShift_bounded α a n hb he).trans (mul_comm _ _)

end StationaryHorizon
