-- Adapted from DirectedLandscapeDOV (Apache-2.0). Only import paths change. See NOTICE.
module

public import HorizonDOV.PathLaws.Frozen.DL.Headline.IsParabolicAiryLineEnsembleLaw
public import HorizonDOV.PathLaws.LastPassage.AirySheetLawUniqueness

@[expose] public section

open MeasureTheory
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL.Draft

def IsAirySheet (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  ∃ P : ProbabilityMeasure LineEnsemble,
    IsParabolicAiryLineEnsembleLaw P ∧ IsAirySheetLaw P σ

end PathLaws.DL.Draft

end
