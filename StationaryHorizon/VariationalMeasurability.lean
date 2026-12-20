module

public import StationaryHorizon.SheetContinuity

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues Set

namespace StationaryHorizon

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- For continuous data the event that a maximum is attained somewhere on
the line is Borel. Compactness is needed only for the witness coordinate. -/
theorem measurable_attainment {F : Ω → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    MeasurableSet {ω | ∃ z, ∀ y, F ω y ≤ F ω z} := by
  let K (m : ℕ) := Icc (-(m:ℝ)) (m:ℝ)
  let A (m : ℕ) := {w : Ω × K m | ∀ y, F w.1 y ≤ F w.1 w.2}
  have he : {ω | ∃ z, ∀ y, F ω y ≤ F ω z} = ⋃ m, Prod.fst '' A m := by
    ext ω
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, hm⟩ := exists_nat_gt |z|
      exact mem_iUnion.mpr ⟨m, (ω, ⟨z, abs_le.mp hm.le⟩), hz, rfl⟩
    · intro hw
      obtain ⟨m, ⟨w,z⟩, hz, rfl⟩ := mem_iUnion.mp hw
      exact ⟨z, hz⟩
  rw [he]
  refine MeasurableSet.iUnion fun m => ?_
  let _ : CompactSpace (K m) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA : IsClosed (A m) := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le
      (hc.comp (continuous_fst.prodMk continuous_const))
      (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  exact (isClosedMap_fst_of_compactSpace _ hA).measurableSet

/-- Borel dependence of a supremum of continuous functions, including
Lean's default value on an unbounded range. -/
theorem measurable_variational_value {F : Ω → ℝ → ℝ} (hc : ∀ y, Continuous (fun ω => F ω y)) :
    Measurable (fun ω => sSup (range (F ω))) := by
  have hle (u : ℝ) : MeasurableSet {ω | ∀ y, F ω y ≤ u} := by
    rw [ofPred_forall]
    exact (isClosed_iInter fun y => isClosed_le (hc y) continuous_const).measurableSet
  have hb : MeasurableSet {ω | BddAbove (range (F ω))} := by
    have he : {ω | BddAbove (range (F ω))} = ⋃ n : ℕ, {ω | ∀ y, F ω y ≤ (n : ℝ)} := by
      ext ω
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨n, hn⟩ := exists_nat_gt u
        exact mem_iUnion.mpr ⟨n, fun y => (hu (mem_range_self y)).trans hn.le⟩
      · intro hw
        obtain ⟨n, hn⟩ := mem_iUnion.mp hw
        exact ⟨n, by rintro _ ⟨y,rfl⟩; exact hn y⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => hle n
  apply measurable_of_Iic
  intro u
  have he : (fun ω => sSup (range (F ω))) ⁻¹' Iic u =
      {ω | ∀ y, F ω y ≤ u} ∪ ({ω | BddAbove (range (F ω))}ᶜ ∩ {_ω : Ω | (0:ℝ) ≤ u}) := by
    ext ω
    change sSup (range (F ω)) ≤ u ↔ (∀ y, F ω y ≤ u) ∨
      (¬ BddAbove (range (F ω)) ∧ 0 ≤ u)
    constructor
    · intro hs
      by_cases hw : BddAbove (range (F ω))
      · exact Or.inl fun y => (le_csSup hw (mem_range_self y)).trans hs
      · exact Or.inr ⟨hw, by rwa [Real.sSup_of_not_bddAbove hw] at hs⟩
    · rintro (hw | ⟨hw,hz⟩)
      · exact csSup_le (range_nonempty _) (by rintro _ ⟨y,rfl⟩; exact hw y)
      · rwa [Real.sSup_of_not_bddAbove hw]
  rw [he]
  exact (hle u).union (hb.compl.inter (measurableSet_le measurable_const measurable_const))

end StationaryHorizon
