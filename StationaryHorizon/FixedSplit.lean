import StationaryHorizon.SplitVariation
import StationaryHorizon.BusemannShift
import StationaryHorizon.HorizontalJumps
import StationaryHorizon.Separation

open MeasureTheory Set PathLaws.DL.Draft

namespace StationaryHorizon

variable {P : ProbabilityMeasure LandscapeField}

/-- At a fixed point the two signs agree on a spatial neighborhood,
simultaneously in every direction. The neighborhood may depend on d. -/
theorem fixed_flat_origin (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ d : ℝ, ∃ ε > (0:ℝ), d ∉ directionJumps g (ε,0) (-ε,0) := by
  obtain ⟨G,hm,hc,hH,he⟩ := busemann_line hp 0
  filter_upwards [busemann_event hp,he,hH.all_equality_intervals hm hc] with g h hv hw
  intro d
  let a := d-1
  let b := d+1
  have ha : a < d := sub_lt_self _ one_pos
  have hb : d < b := lt_add_one _
  obtain ⟨l,r,hl,hr,hi⟩ := (hw a b (ha.trans hb)).2
  let ε := min (-l) r
  have hε : 0 < ε := lt_min (neg_pos.mpr hl) hr
  have h₁ : -ε ∈ Icc l r :=
    ⟨by linarith only [show ε ≤ -l from min_le_left _ _], (neg_neg_of_pos hε).le.trans hr.le⟩
  have h₂ : ε ∈ Icc l r := ⟨hl.le.trans hε.le,min_le_right _ _⟩
  have hlr : -ε ≤ ε := (neg_neg_of_pos hε).le.trans hε.le
  have hf : HorizontalVersion g 0 (G g) := hv
  have heq : busemann (landscapeValue g) a .right (ε,0) (-ε,0) =
      busemann (landscapeValue g) b .right (ε,0) (-ε,0) := by
    rw [(hf.increment h (-ε) ε a).1,(hf.increment h (-ε) ε b).1,(hi _).mpr h₁,(hi _).mpr h₂]
  refine ⟨ε,hε,fun hn => hn (le_antisymm ?_ ?_)⟩
  · exact h.compare (.inr ⟨rfl,rfl,rfl⟩) hlr 0
  · exact ((h.compare (σ := .right) (τ := .right) (.inl hb) hlr 0).trans_eq heq.symm).trans
      (h.compare (.inl ha) hlr 0)

theorem fixed_flat (hp : IsDirectedLandscapeLaw P) (x s : ℝ) :
    ∀ᵐ g ∂P.toMeasure, ∀ d : ℝ, x ∉ VariationSet (directionGap g s d) := by
  filter_upwards [busemann_event hp,(translate_preserving hp (x,s)).quasiMeasurePreserving.ae
    (fixed_flat_origin hp)] with g h hf
  intro d hx
  obtain ⟨ε,he,hn⟩ := hf d
  apply hn
  intro hw
  rw [h.translate (x,s),h.translate (x,s)] at hw
  apply (h.jump_iff (x-ε) (x+ε) s).mpr (hx ε he).ne
  simpa only [Prod.mk_add_mk,zero_add,sub_eq_add_neg,add_comm ε x,add_comm (-ε) x] using hw

/-- Theorem 2.10(ii). Local agreement for the horizon and fixed-point
uniqueness suffice without a separate disjointness estimate. -/
theorem fixed_no_split (hp : IsDirectedLandscapeLaw P) (p : SpaceTimePoint) :
    ∀ᵐ g ∂P.toMeasure, ¬ ∃ d, SplitAt g p d := by
  rcases p with ⟨x,s⟩
  filter_upwards [ordered_event hp,fixed_no_fork hp (x,s),fixed_flat hp x s] with g h hn hf
  rintro ⟨d,hd⟩
  exact hn d .left (h.split_extra hd (hf d)).1.nonunique

end StationaryHorizon
