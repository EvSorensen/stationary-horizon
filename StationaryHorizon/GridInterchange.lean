import StationaryHorizon.GridOut
import StationaryHorizon.GridPairCompare
import StationaryHorizon.GridAxes

namespace StationaryHorizon

/-- Interchange of two successive exponential queues is a deterministic
identity whenever the variational problems have stable inputs. -/
theorem grid_interchange {s a i : GridRow}
    (h : GridStable s a) (ha : GridStable a i) (hs : GridStable s (gridD a i))
    (hr : GridStable (gridR s a) i)
    (hd : GridStable (gridD s a) (gridD (gridR s a) i)) :
    gridD s (gridD a i) = gridD (gridD s a) (gridD (gridR s a) i) := by
  let F := gridPrimitive i
  have hf : gridDiff F = i := grid_primitive_diff i
  rw [← hf] at ha hs hr hd
  have he : latticeOut s (latticeOut a F) =
      latticeOut (gridD s a) (latticeOut (gridR s a) F) := by
    funext m
    have hu := latticeOut_pair ha hs m
    have hv := latticeOut_pair hr hd m
    apply le_antisymm
    · obtain ⟨k,j,hk,hm,hw⟩ := hu.1
      obtain ⟨l,hl,hlm,hle⟩ := (pair_comparison h hk hm).1
      rw [hw]
      exact le_trans (add_le_add le_rfl hle) (hv.2 ⟨k,l,hl,hlm,rfl⟩)
    · obtain ⟨k,j,hk,hm,hw⟩ := hv.1
      obtain ⟨l,hl,hlm,hle⟩ := (pair_comparison h hk hm).2
      rw [hw]
      exact le_trans (add_le_add le_rfl hle) (hu.2 ⟨k,l,hl,hlm,rfl⟩)
  simpa only [latticeOut_diff,hf] using congrArg gridDiff he

end StationaryHorizon
