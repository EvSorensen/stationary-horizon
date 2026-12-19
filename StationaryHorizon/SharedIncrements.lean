import StationaryHorizon.RowIdentification
import StationaryHorizon.SpatialRowCoupling
import StationaryHorizon.CoupledMaps
import StationaryHorizon.RecoverLandscape

open PathLaws PathLaws.DL PathLaws.DL.Draft MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance (i : StrictTimeRectangleIndex) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- The only coupling input needed for B.3 is a coupling of Brownian
increments on disjoint strips at each positive integer scale. -/
theorem spatial_coupling_of_shared_increments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure RowEnvironment} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {k : ℕ} {D : ProbabilityMeasure LandscapeField} (hd : IsDirectedLandscapeLaw D)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ) (hi : iIndepFun readRows μ)
    {U : ℕ → Option (Fin k) → Ω → RowEnvironment}
    (hu : ∀ n j, MeasurePreserving (U n j) ν μ)
    (hind : ∀ n, iIndepFun (fun i => U n (some i)) ν)
    (ha : ∀ n : ℕ, 0 < n → ∀ i ω, StripAgreement (U n none ω) (U n (some i) ω)
      n (rowScale n) (i.val+1)) :
    ∃ (Q : ProbabilityMeasure (Option (Fin k) → BoxPaths))
      (L : (Option (Fin k) → BoxPaths) → LandscapeField)
      (W : Fin k → (Option (Fin k) → BoxPaths) → LandscapeField),
      SpatialCoupling D Q.toMeasure L W := by
  obtain ⟨ψ,hψ,ht⟩ := interpolantLaw_subseq hd hw hi
  let N (n : ℕ) := ψ (n+1)
  have hN : Tendsto N atTop atTop := hψ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  let f (n : ℕ) : RowEnvironment → BoxPaths := interpolateRows (N n)
  have hf (n) : AEMeasurable (f n) μ := interpolateRows_aemeasurable hw _
  obtain ⟨P,Q,φ,hφ,hp,hq,hm,hind'⟩ := coupled_maps (E := BoxPaths)
    (U := fun n => U (N n)) (fun n => hu _) (fun n => hind _)
    (f := f) hf
    (p := fun n => interpolantLaw hw (N n)) (fun _ => rfl)
    (ht.comp (tendsto_add_atTop_nat 1))
  obtain ⟨G,hG,hg,hr⟩ := recover_landscapes hm
  refine ⟨Q,fun b => G (b none),fun i b => G (b (some i)),?_⟩
  refine spatial_coupling_of_joint_rows (U := fun n => U (N (φ n)))
    (N := fun n => N (φ n)) hd hw hi (fun n => hu _) (hN.comp hφ.tendsto_atTop)
    ?_ hp hq hg (hind'.comp (fun _ => G) (fun _ => hG)) hr
  intro n i ω
  exact ha _ (lt_of_lt_of_le (Nat.succ_pos (φ n)) (hψ.id_le (φ n+1))) i ω

end
end StationaryHorizon
