-- Adapted from DirectedLandscapeDOV (Apache-2.0). Only import paths change. See NOTICE.
module

public import PathLaws.LastPassage.RescaledBrownianMelon
public import HorizonDOV.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

@[expose] public section

open Filter MeasureTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL.Draft

def IsParabolicAiryLineEnsembleLaw (P : ProbabilityMeasure LineEnsemble) : Prop :=
  ∃ Q : ℕ → ProbabilityMeasure LineEnsemble,
    (∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) ∧
    Tendsto Q atTop (𝓝 P)

end PathLaws.DL.Draft

end
