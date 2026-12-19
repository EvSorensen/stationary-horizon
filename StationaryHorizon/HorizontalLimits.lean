import StationaryHorizon.RegularDirections

open Filter Set PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {g : LandscapeField} {d : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {u z : ι → ℝ}

/-- Theorem 5.1(vii), including nets directed at an exceptional slope. -/
theorem BusemannEvent.horizontal_limits (h : BusemannEvent g) {x y : ℝ} (hxy : x ≤ y)
    (s : ℝ) (hu : Tendsto u l atTop) (hz : Tendsto (fun i => z i / u i) l (𝓝 d)) :
    let F := fun i => landscapeValue g y s (z i) (u i) - landscapeValue g x s (z i) (u i)
    busemann (landscapeValue g) d .left (y,s) (x,s) ≤ liminf F l ∧
      liminf F l ≤ limsup F l ∧ limsup F l ≤ busemann (landscapeValue g) d .right (y,s) (x,s) := by
  intro F
  let a := |x|+|y|+|s|+1
  obtain ⟨ε,he,hw⟩ := h.bracket d (show 0 < a by unfold a; positivity)
  have hb : ∀ᶠ i in l, busemann (landscapeValue g) d .left (y,s) (x,s) ≤ F i ∧
      F i ≤ busemann (landscapeValue g) d .right (y,s) (x,s) := by
    filter_upwards [hu.eventually hw,eventually_in_cone hu hz he] with i hi hv
    have h₁ := abs_nonneg x
    have h₂ := abs_nonneg y
    have h₃ := abs_nonneg s
    have ht := hi _ hv.1 x y s (by unfold a; linarith) (by unfold a; linarith)
      (by unfold a; linarith) hxy
    rwa [hv.2] at ht
  have hu' : l.IsBoundedUnder (· ≤ ·) F := ⟨_,eventually_map.mpr (hb.mono fun _ hi => hi.2)⟩
  have hl' : l.IsBoundedUnder (· ≥ ·) F := ⟨_,eventually_map.mpr (hb.mono fun _ hi => hi.1)⟩
  exact ⟨le_liminf_of_le hu'.isCoboundedUnder_ge (hb.mono fun _ hi => hi.1),
    liminf_le_limsup hu' hl',limsup_le_of_le hl'.isCoboundedUnder_le (hb.mono fun _ hi => hi.2)⟩

end
end StationaryHorizon
