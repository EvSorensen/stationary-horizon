import StationaryHorizon.RectangleCover
import StationaryHorizon.RowError
import StationaryHorizon.StripComparison
import StationaryHorizon.SupportApproximation

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {μ : Measure RowEnvironment} [IsProbabilityMeasure μ] {ν : Measure Ω}

local instance (i : StrictTimeRectangleIndex) : CompactSpace (strictTimeRectangle i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- At almost every joint limit, recover simultaneous raw approximations
on all rectangles. The dependence of the rows across copies may vary
arbitrarily with scale. Each individual row environment has a fixed law. -/
theorem joint_row_approximation (hw : ∀ k, IsTwoSidedBrownianReal (readRows k) μ)
    (hi : iIndepFun readRows μ) {U : ℕ → J → Ω → RowEnvironment}
    (hu : ∀ n j, MeasurePreserving (U n j) ν μ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {P : ℕ → ProbabilityMeasure (J → BoxPaths)} {Q : ProbabilityMeasure (J → BoxPaths)}
    (hp : ∀ n, ν.map (fun ω j => interpolateRows (N n) (U n j ω)) = (P n).toMeasure)
    (hq : Tendsto P atTop (𝓝 Q)) :
    ∀ᵐ b ∂Q.toMeasure, ∃ (φ : ℕ → ℕ) (ω : ℕ → Ω), Tendsto φ atTop atTop ∧
      ∀ (j : J) (g : LandscapeField), b j = physicalRestrictions g →
        RectangleConvergence
          (fun n => scaledRows (U (φ n) j (ω n)) (N (φ n))) (landscapeValue g) := by
  let Y (n : ℕ) (ω : Ω) (j : J) : BoxPaths := interpolateRows (N n) (U n j ω)
  have hm (n : ℕ) : AEMeasurable (Y n) ν :=
    AEMeasurable.of_eval fun j => (interpolateRows_aemeasurable hw (N n)).comp_quasiMeasurePreserving
      (hu n j).quasiMeasurePreserving
  let bad (a : J × StrictTimeRectangleIndex × ℕ) (n : ℕ) :=
    U n a.1 ⁻¹' rowError a.2.1 (1/((a.2.2:ℝ)+1)) (N n)
  have hb (a) : Tendsto (fun n => ν (bad a n)) atTop (𝓝 0) := by
    have ht := rowError_tendsto hw hi a.2.1 (show 0 < 1/((a.2.2:ℝ)+1) by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht.comp hN)
      (fun _ => zero_le) (fun n => (hu n a.1).measure_preimage_le _)
  filter_upwards [support_approximation hm hp hq hb] with b h
  obtain ⟨φ,ω,hφ,hy,he⟩ := h
  refine ⟨φ,ω,hφ,?_⟩
  intro j g hg
  have ht := tendsto_pi_nhds.mp hy j
  rw [hg] at ht
  apply rectangleConvergence_of_interpolants ht
  intro i m
  filter_upwards [he (j,i,m)] with n hn
  intro p
  exact le_of_not_gt fun hgt => hn ⟨p,hgt⟩

end
end StationaryHorizon
