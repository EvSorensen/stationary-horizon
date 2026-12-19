import StationaryHorizon.MarkedBox
import StationaryHorizon.ShiftJumps

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped ENNReal NNReal

namespace StationaryHorizon

noncomputable section

def backwardJump (g : ℝ → PinnedPath) (d : ℝ) : WienerPath :=
  ⟨fun s => -jumpProfile g d (-(s:ℝ)),by
    unfold jumpProfile
    exact ((((g d).val.continuous.comp NNReal.continuous_coe.neg).sub
      ((leftProfile g d).continuous.comp NNReal.continuous_coe.neg))).neg⟩

/-- The mark on the opposite side comes first. Reflecting this
process gives the order of the two marks in Theorem 8.13. -/
def pairedArrivals (g : ℝ → PinnedPath) :=
  jumpPoints g fun p => (p,onsetMark (backwardJump g p.2),onsetMark (forwardJump g p.2))

def pairBox (t a b : ℝ) (B A : Set WienerPath) := arrivalBox t a b ×ˢ (B ×ˢ A)

theorem pairBox_measurable (t a b : ℝ) {B A : Set WienerPath}
    (hB : MeasurableSet B) (hA : MeasurableSet A) : MeasurableSet (pairBox t a b B A) :=
  (arrivalBox_measurable _ _ _).prod (hB.prod hA)

theorem pairBox_count {g : ℝ → PinnedPath} (hd : IsCadlag (fun d => (g d).val))
    (ho : OrderedProfiles g) {t : ℝ≥0} (ht : 0 < t) {B A : Set WienerPath}
    (hB : MeasurableSet B) (hA : MeasurableSet A) (a b : ℝ) :
    pairedArrivals g (pairBox t a b B A) =
      ∑' ξ, {d | d ∈ Ioc a b ∩ incrementJumps g 0 t ∧
        onsetMark (backwardJump g d) ∈ B ∧ onsetMark (forwardJump g d) ∈ A}.indicator
          (fun _ => (1:ℝ≥0∞)) ξ := by
  rw [pairedArrivals,jumpPoints_apply _ (pairBox_measurable _ _ _ hB hA)]
  apply tsum_congr
  intro ξ
  congr 2
  ext d
  simp only [pairBox,arrivalBox,mem_prod,mem_Iio,NNReal.coe_lt_coe,
    mem_inter_iff,← forwardJump_onset hd ho d ht]
  tauto

theorem pairBox_split (g : ℝ → PinnedPath) (t : ℝ) {B A : Set WienerPath}
    (hB : MeasurableSet B) (hA : MeasurableSet A) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    pairedArrivals g (pairBox t a b B A) =
      pairedArrivals g (pairBox t a c B A) + pairedArrivals g (pairBox t c b B A) := by
  have he : pairBox t a b B A = pairBox t a c B A ∪ pairBox t c b B A := by
    unfold pairBox arrivalBox
    rw [← union_prod,← prod_union,Ioc_union_Ioc_eq_Ioc hac hcb]
  rw [he,measure_union _ (pairBox_measurable _ _ _ hB hA)]
  exact disjoint_left.mpr fun _ h₁ h₂ => h₂.1.2.1.not_ge h₁.1.2.2

end
end StationaryHorizon
