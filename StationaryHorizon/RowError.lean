import StationaryHorizon.ScaledRows
import PathLaws.LastPassage.BrownianTemporalGridContinuumUniform
import PathLaws.LastPassage.BrownianTemporalGridGlobalLimit

open PathLaws PathLaws.DL MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace StationaryHorizon

noncomputable section

def readRows (k : ℤ) (W : RowEnvironment) := W k

def interpolateRows (n : ℕ) :=
  brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ readRows n

def rowError (i : StrictTimeRectangleIndex) (ε : ℝ) (n : ℕ) : Set RowEnvironment :=
  {W | ∃ p : strictTimeRectangle i,
    ε < |scaledRows W n (p.val 0) (p.val 2) (p.val 1) (p.val 3) - interpolateRows n W i p|}

variable {μ : Measure RowEnvironment} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem interpolateRows_aemeasurable (hw : ∀ k, IsTwoSidedBrownianReal (readRows k) μ)
    (n : ℕ) : AEMeasurable (interpolateRows n) μ :=
  aemeasurable_brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ readRows hw n

private theorem sequence_scaled (i : StrictTimeRectangleIndex) (k : ℕ)
    (p : strictTimeRectangle i) (W : RowEnvironment) :
    brownianSequenceContinuumEvaluation (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) readRows k p W =
    scaledRows W (brownianSequenceIndex (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) k) (p.val 0) (p.val 2) (p.val 1) (p.val 3) := by
  unfold brownianSequenceContinuumEvaluation
  exact (scaledRows_readout readRows W _ _ _ _).symm

/-- Uniform convergence in probability on each canonical rectangle, at
the same original scale for all rectangles. Outer measure is enough. -/
theorem rowError_tendsto (hw : ∀ k, IsTwoSidedBrownianReal (readRows k) μ)
    (hi : iIndepFun readRows μ) (i : StrictTimeRectangleIndex) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ (rowError i ε n)) atTop (𝓝 0) := by
  let start := brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)
  let E (k : ℕ) : Set RowEnvironment := {W | ∃ p : strictTimeRectangle i,
    ε < |brownianSequenceContinuumEvaluation (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) readRows k p W -
      brownianSequenceField (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
        (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) readRows k W p|}
  have ht : Tendsto (fun k => μ (E k)) atTop (𝓝 0) :=
    brownianSequence_continuum_uniform_tendsto (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) μ readRows hw hi ε hε
  apply (ht.comp (tendsto_sub_atTop_nat start)).congr'
  filter_upwards [eventually_ge_atTop start] with n hn
  change μ (E (n-start)) = μ (rowError i ε n)
  apply congrArg μ
  ext W
  apply exists_congr
  intro p
  rw [sequence_scaled, brownianJointIndex_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ i n hn,
    interpolateRows, brownianJointField_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ readRows i n hn]

end
end StationaryHorizon
