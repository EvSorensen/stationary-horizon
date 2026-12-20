-- Adapted from DirectedLandscapeDOV (Apache-2.0). Only import paths change. See NOTICE.
module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

@[expose] public section

namespace PathLaws.DL.Draft

abbrev AirySheetCouplingSpace := C(ℝ × ℝ, ℝ) × (∀ n : ℕ, RowProfiles n)

end PathLaws.DL.Draft

end
