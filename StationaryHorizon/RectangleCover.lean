import StationaryHorizon.ExcursionWitness
import StationaryHorizon.LandscapeSlab
import PathLaws.LastPassage.BrownianTemporalGridGlobalLimit

open PathLaws PathLaws.DL Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

abbrev BoxPaths := ∀ i : StrictTimeRectangleIndex, C(strictTimeRectangle i, ℝ)

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- A countable cover suffices for the deterministic excursion argument.
The physical order of coordinates upstream is space, space, time, time. -/
theorem rectangleConvergence_of_cover {F : ℕ → PassageField} {g : LandscapeField}
    (h : ∀ i : StrictTimeRectangleIndex, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ p : strictTimeRectangle i,
        |F n (p.val 0) (p.val 2) (p.val 1) (p.val 3) - physicalRestrictions g i p| ≤ ε) :
    RectangleConvergence F (landscapeValue g) := by
  intro R a b c d _ _ hbc _ ε hε
  let K := brownianPhysicalRectangle R a b c d
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)
  let lift : K → {z : Fin 4 → ℝ // z 2 < z 3} := fun z =>
    ⟨z.val, lt_of_le_of_lt (z.property.2 2) (hbc.trans_le (z.property.1 3))⟩
  have hc : Continuous lift := continuous_subtype_val.subtype_mk _
  obtain ⟨S,hS⟩ := (isCompact_univ.image hc).elim_finite_subcover
    (fun i => interior (strictTimeLiftedRectangle i)) (fun _ => isOpen_interior)
    (by rw [strictTimeLiftedRectangle_interior_cover]; exact subset_univ _)
  have he : ∀ᶠ n in atTop, ∀ i : S, ∀ p : strictTimeRectangle i.val,
      |F n (p.val 0) (p.val 2) (p.val 1) (p.val 3) - physicalRestrictions g i.val p| ≤ ε :=
    eventually_all.mpr fun i => h i.val ε hε
  filter_upwards [he] with n hn
  intro x s y t hx hy ha hb hc hd
  have hm : ![x,y,s,t] ∈ K := by
    constructor
    · intro j
      fin_cases j
      exact (abs_le.mp hx).1
      exact (abs_le.mp hy).1
      exact ha
      exact hc
    · intro j
      fin_cases j
      exact (abs_le.mp hx).2
      exact (abs_le.mp hy).2
      exact hb
      exact hd
  let p : K := ⟨_,hm⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hS (mem_image_of_mem lift (mem_univ p)))
  have hst := lt_of_le_of_lt hb (hbc.trans_le hc)
  rw [landscapeValue, dite_eq_left hst]
  have hw : lift p ∈ strictTimeLiftedRectangle i := interior_subset hi'
  exact hn ⟨i,hi⟩ ⟨p.val,hw⟩

/-- Transfer uniform convergence of continuous interpolants to the
possibly discontinuous raw fields, with a countable set of tolerances. -/
theorem rectangleConvergence_of_interpolants {F : ℕ → PassageField} {g : LandscapeField}
    {Y : ℕ → BoxPaths} (hy : Tendsto Y atTop (𝓝 (physicalRestrictions g)))
    (he : ∀ i : StrictTimeRectangleIndex, ∀ m : ℕ, ∀ᶠ n in atTop, ∀ p : strictTimeRectangle i,
      |F n (p.val 0) (p.val 2) (p.val 1) (p.val 3) - Y n i p| ≤ 1/((m:ℝ)+1)) :
    RectangleConvergence F (landscapeValue g) := by
  apply rectangleConvergence_of_cover
  intro i ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [he i m, (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hy i)) _ (half_pos hε)]
    with n hn hd
  intro p
  have h := (ContinuousMap.dist_apply_le_dist (f := Y n i) (g := physicalRestrictions g i) p).trans hd.le
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ (Y n i p) _).trans (by linarith only [hn p,hm,h])

end
end StationaryHorizon
