import StationaryHorizon.JumpOnset

open MeasureTheory PathLaws PathLaws.Queues PathLaws.Cadlag Set
open scoped NNReal ENNReal

namespace StationaryHorizon

noncomputable section

/-- The time coordinate is real, so the intensity can use ordinary
Lebesgue measure on the plane. Non-hits contribute no atom. -/
def jumpPoints {M : Type*} [MeasurableSpace M] (g : ℝ → PinnedPath)
    (label : ℝ × ℝ → M) : Measure M := by
  classical
  exact Measure.sum fun ξ : ℝ =>
    if (PositiveTimes (forwardJump g ξ)).Nonempty then
      Measure.dirac (label (onset (forwardJump g ξ),ξ)) else 0

def arrivals (g : ℝ → PinnedPath) := jumpPoints g id

def markedArrivals (g : ℝ → PinnedPath) :=
  jumpPoints g (fun p => (p,onsetMark (forwardJump g p.2)))

def arrivalBox (t a b : ℝ) := Iio t ×ˢ Ioc a b

theorem arrivalBox_measurable (t a b : ℝ) : MeasurableSet (arrivalBox t a b) :=
  measurableSet_Iio.prod measurableSet_Ioc

variable {g : ℝ → PinnedPath}

theorem jumpPoints_apply {M : Type*} [MeasurableSpace M] (label : ℝ × ℝ → M)
    {S : Set M} (hS : MeasurableSet S) :
    jumpPoints g label S =
      ∑' ξ : ℝ, {u | (PositiveTimes (forwardJump g u)).Nonempty ∧
        label (onset (forwardJump g u),u) ∈ S}.indicator (fun _ => (1:ℝ≥0∞)) ξ := by
  classical
  rw [jumpPoints,Measure.sum_apply _ hS]
  apply tsum_congr
  intro ξ
  by_cases h : (PositiveTimes (forwardJump g ξ)).Nonempty
  · simp [h,Measure.dirac_apply' _ hS,indicator]
  · simp [h,indicator]

theorem arrivals_box (hd : IsCadlag (fun t => (g t).val)) (ho : OrderedProfiles g)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ}
    (hf : (Ioc a b ∩ incrementJumps g 0 t).Finite) :
    arrivals g (arrivalBox t a b) = ((Ioc a b ∩ incrementJumps g 0 t).ncard : ℝ≥0∞) := by
  classical
  rw [arrivals,jumpPoints_apply _ (arrivalBox_measurable _ _ _)]
  have he : {u | (PositiveTimes (forwardJump g u)).Nonempty ∧
      id ((onset (forwardJump g u):ℝ),u) ∈ arrivalBox t a b} =
      Ioc a b ∩ incrementJumps g 0 t := by
    ext ξ
    simp only [mem_ofPred_eq,arrivalBox,id_eq,mem_prod,mem_Iio,mem_inter_iff,
      NNReal.coe_lt_coe,← forwardJump_onset hd ho ξ ht]
    tauto
  rw [he,tsum_eq_sum (s := hf.toFinset)]
  · rw [Set.ncard_eq_toFinset_card _ hf]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) ?_) (by simp)
    exact fun x hx => indicator_of_mem (hf.mem_toFinset.mp hx) _
  · intro x hx
    exact indicator_of_notMem (by simpa using hx) _

theorem markedArrivals_fst {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    markedArrivals g (S ×ˢ univ) = arrivals g S := by
  rw [markedArrivals,arrivals,jumpPoints_apply _ (hS.prod MeasurableSet.univ),
    jumpPoints_apply _ hS]
  simp

end
end StationaryHorizon
