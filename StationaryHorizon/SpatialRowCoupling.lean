import StationaryHorizon.JointRowApproximation

open PathLaws PathLaws.DL PathLaws.DL.Draft MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace StationaryHorizon

noncomputable section

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- Each limit copy is glued from its own coordinates. The prelimit
agreement of increments suffices for exact equality at short times. -/
theorem spatial_coupling_of_joint_rows {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure RowEnvironment} [IsProbabilityMeasure μ] {ν : Measure Ω}
    {k : ℕ} {D : ProbabilityMeasure LandscapeField} (hd : IsDirectedLandscapeLaw D)
    (hw : ∀ j, IsTwoSidedBrownianReal (readRows j) μ) (hi : iIndepFun readRows μ)
    {U : ℕ → Option (Fin k) → Ω → RowEnvironment}
    (hu : ∀ n j, MeasurePreserving (U n j) ν μ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ha : ∀ n i ω, StripAgreement (U n none ω) (U n (some i) ω)
      (N n) (rowScale (N n)) (i.val+1))
    {P : ℕ → ProbabilityMeasure (Option (Fin k) → BoxPaths)}
    {Q : ProbabilityMeasure (Option (Fin k) → BoxPaths)}
    (hp : ∀ n, ν.map (fun ω j => interpolateRows (N n) (U n j ω)) = (P n).toMeasure)
    (hq : Tendsto P atTop (𝓝 Q))
    {G : BoxPaths → LandscapeField}
    (hg : ∀ j, MeasurePreserving (fun b => G (b j)) Q.toMeasure D.toMeasure)
    (hi' : iIndepFun (fun i b => G (b (some i))) Q.toMeasure)
    (hr : ∀ᵐ b ∂Q.toMeasure, ∀ j, b j = physicalRestrictions (G (b j))) :
    SpatialCoupling D Q.toMeasure (fun b => G (b none)) (fun i b => G (b (some i))) := by
  apply spatial_coupling_of_approximation hd (hg none) (fun i => hg (some i)) hi'
  filter_upwards [joint_row_approximation hw hi hu hN hp hq, hr] with b hb he
  obtain ⟨φ,ω,hφ,hb⟩ := hb
  intro i
  refine ⟨_,_,hb none _ (he none),hb (some i) _ (he (some i)),?_⟩
  exact scaledRows_comparison (tendsto_natCast_atTop_atTop.comp (hN.comp hφ))
    (.of_forall fun n => ha (φ n) i (ω n))

end
end StationaryHorizon
