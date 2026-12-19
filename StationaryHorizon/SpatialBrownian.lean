import StationaryHorizon.SharedRows
import StationaryHorizon.SharedIncrements
import StationaryHorizon.MixingFromCoupling

open PathLaws PathLaws.DL PathLaws.DL.Draft MeasureTheory ProbabilityTheory Filter

namespace StationaryHorizon

noncomputable section

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

variable {P : ProbabilityMeasure LandscapeField}

/-- Lemma B.3, using Brownian last passage. At every scale the central
array is made from the independent copies by switching paths at the
midpoints between consecutive windows. -/
theorem landscape_spatial_coupling (hp : IsDirectedLandscapeLaw P) (k : ℕ) :
    ∃ (Q : ProbabilityMeasure (Option (Fin k) → BoxPaths))
      (L : (Option (Fin k) → BoxPaths) → LandscapeField)
      (W : Fin k → (Option (Fin k) → BoxPaths) → LandscapeField),
      SpatialCoupling P Q.toMeasure L W := by
  obtain ⟨μ,hμ,hb⟩ := standard_row_exists
  let U (n : ℕ) : Option (Fin k) → RowArray → RowEnvironment
    | none => sharedRows k n (rowScale n)
    | some i => arrayColumn (i.val+1)
  refine spatial_coupling_of_shared_increments (ν := arrayLaw μ) (U := U) hp
    (rowLaw_brownian hb) rowLaw_independent ?_ (fun n => arrayColumn_independent k) ?_
  · intro n j
    cases j with
    | none => exact sharedRows_preserving hb k n _
    | some i => exact arrayColumn_preserving _
  · intro n hn i ω
    exact sharedRows_agree i n (by unfold rowScale; positivity) ω

/-- Lemma B.4. In particular this includes both purely spatial directions. -/
theorem landscape_mixing (hp : IsDirectedLandscapeLaw P)
    {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) :
    MixingAlong P.toMeasure (fun z : ℝ => moveField (a*z) (b*z) 0) atTop := by
  obtain ⟨Q,L,W,h⟩ := landscape_spatial_coupling hp 2
  exact h.mixing hp hne

/-- Theorem 5.3(ii). Joint mixing of the landscape and the signed
Busemann fields along every nonzero space-time direction. -/
theorem busemann_mixing (hp : IsDirectedLandscapeLaw P)
    {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) {κ : Type*} (d : κ → ℝ) (σ : κ → BusemannSide) :
    ∃ W : LandscapeField → κ → BusemannField, Measurable W ∧
      (∀ᵐ g ∂P.toMeasure, ∀ j p q, W g j (p,q) =
        busemann (landscapeValue g) (d j) (σ j) p q) ∧
      (∀ r : SpaceTimePoint, ∀ᵐ g ∂P.toMeasure, ∀ j p q, W (moveField r.1 r.2 0 g) j (p,q) =
        W g j (p+r,q+r)) ∧ JointMixing P (fun z : ℝ => (a*z,b*z)) atTop W := by
  obtain ⟨W,hm,he,hs⟩ := busemann_stationary hp d σ
  exact ⟨W,hm,he,fun r => (hs r).2,
    MixingAlong.joint (r := fun z : ℝ => (a*z,b*z)) (landscape_mixing hp hne) hm⟩

end
end StationaryHorizon
