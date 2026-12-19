import StationaryHorizon.LandscapeCylinders
import StationaryHorizon.IndependentCut
import StationaryHorizon.BusemannShift

open Filter Set MeasureTheory ProbabilityTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {P : ProbabilityMeasure LandscapeField} {ι : Type*} {l : Filter ι}
    {r : ι → SpaceTimePoint}

theorem observation_time_bound (I : Finset LandscapeDomain) :
    ∃ M : ℝ, ∀ i : I, -M ≤ i.val.val 2 ∧ i.val.val 3 ≤ M := by
  obtain ⟨M,hM⟩ := (finite_range (fun i : I => |i.val.val 2| + |i.val.val 3|)).bddAbove
  refine ⟨M,fun i => ?_⟩
  have h := hM (mem_range_self i)
  constructor <;> linarith [neg_le_abs (i.val.val 2),le_abs_self (i.val.val 3),
    abs_nonneg (i.val.val 2),abs_nonneg (i.val.val 3)]

theorem separated_observations (hp : IsDirectedLandscapeLaw P)
    (hr : Tendsto (fun i => |(r i).2|) l atTop) (I J : Finset LandscapeDomain) :
    ∀ᶠ i in l, IndepFun (observeField I)
      (observeField J ∘ moveField (r i).1 (r i).2 0) P.toMeasure := by
  obtain ⟨_,_,h⟩ := hp
  obtain ⟨A,ha⟩ := observation_time_bound I
  obtain ⟨B,hb⟩ := observation_time_bound J
  filter_upwards [hr.eventually (eventually_ge_atTop (A+B))] with i hi
  let p := fun j : I => j.val
  let q := fun j : J => movePoint (r i).1 (r i).2 0 j.val
  have he : observeField J ∘ moveField (r i).1 (r i).2 0 =
      (fun g : LandscapeField => fun j => g (q j)) := by
    funext g j
    simp [observeField,moveField,moveLandscape,q]
  rw [he]
  rcases le_abs.mp hi with hpos|hneg
  · refine independent_time_cut h A p q (fun j => (ha j).2) ?_
    intro j
    change A ≤ j.val.val 2 + (r i).2
    linarith [(hb j).1]
  · apply IndepFun.symm
    refine independent_time_cut h (-A) q p ?_ (fun j => (ha j).1)
    intro j
    change j.val.val 3 + (r i).2 ≤ -A
    linarith [(hb j).2]

/-- Lemma B.4 whenever the absolute time displacement tends to infinity.
No restriction on the accompanying spatial displacement is needed. -/
theorem landscape_time_mixing (hp : IsDirectedLandscapeLaw P)
    (hr : Tendsto (fun i => |(r i).2|) l atTop) :
    MixingAlong P.toMeasure (fun i => moveField (r i).1 (r i).2 0) l := by
  refine mixing_on_generators (fun i => translate_preserving hp (r i))
    landscapeCylinders_generate landscapeCylinders_pi landscapeCylinders_univ
    landscapeCylinders_measurable ?_
  rintro _ ⟨I,A,hA,rfl⟩ _ ⟨J,B,hB,rfl⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [separated_observations hp hr I J] with i hi
  have h₁ := hi.measure_inter_preimage_eq_mul A B hA hB
  rw [preimage_comp,(translate_preserving hp (r i)).measure_preimage
    (measurable_observeField J hB).nullMeasurableSet] at h₁
  unfold Measure.real
  rw [h₁,ENNReal.toReal_mul]

end
end StationaryHorizon
