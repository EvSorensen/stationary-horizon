import StationaryHorizon.FiniteFiber
import StationaryHorizon.ClosedSites

open Set MeasureTheory

namespace StationaryHorizon

theorem measurable_finite_sites (R : ℝ) :
    MeasurableSet {p : C(ℝ,ℝ) × C(ℝ,ℝ) |
      (crossingSites R p.1 p.2).Finite} := by
  let I := Icc (-(R-1)) (R-1)
  let S := fun p : C(ℝ,ℝ) × C(ℝ,ℝ) =>
    {x : I | x.val ∈ crossingSites R p.1 p.2}
  have hc : IsClosed {z : (C(ℝ,ℝ) × C(ℝ,ℝ)) × I | z.2 ∈ S z.1} := by
    apply isClosed_crossingSites (X := (C(ℝ,ℝ) × C(ℝ,ℝ)) × I) (R := R) (z := fun z => z.2.val)
      (L := fun z => z.1.1) (H := fun z => z.1.2)
    · exact continuous_snd.subtype_val
    · intro f hf
      exact continuous_fst.fst.eval hf
    · intro f hf
      exact continuous_fst.snd.eval hf
  have he (p : C(ℝ,ℝ) × C(ℝ,ℝ)) : (crossingSites R p.1 p.2).Finite ↔ (S p).Finite := by
    have hi : Subtype.val '' S p = crossingSites R p.1 p.2 := by
      ext z
      exact ⟨fun ⟨_,hx,e⟩ => e ▸ hx,fun hz => ⟨⟨z,abs_le.mp hz.1⟩,hz,rfl⟩⟩
    rw [← hi]
    exact finite_image_iff Subtype.val_injective.injOn
  simp_rw [he]
  exact measurable_finite_fiber S hc

end StationaryHorizon
