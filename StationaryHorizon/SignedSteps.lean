import StationaryHorizon.RationalSteps
import StationaryHorizon.GapRegularity

open Set Filter PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

noncomputable section

variable {L : ℝ → ℝ → ℝ → ℝ → ℝ} {d e ε a : ℝ} {σ τ : BusemannSide}

theorem BusemannSide.nested (τ : BusemannSide) (he : e ∈ σ.interval d ε) :
    ∃ δ : ℝ, 0 < δ ∧ τ.interval e δ ⊆ σ.interval d ε := by
  have hop : IsOpen (σ.interval d ε) := by cases σ <;> exact isOpen_Ioo
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds he)
  refine ⟨δ,hδ,fun r hr => hb ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [τ.bounds hr]

/-- Theorem 5.1(v) on boxes. Both signed processes are constant on each
side of the given direction, possibly with different values on the two sides. -/
theorem RationalSteps.stick (h : RationalSteps L) (d : ℝ) (σ : BusemannSide) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e ∈ σ.interval d ε, ∀ τ : BusemannSide,
      ∀ p q : SpaceTimePoint, inBox a p → inBox a q →
        busemann L e τ p q = busemann L d σ p q := by
  obtain ⟨ε,he,hw⟩ := h a d σ ha
  refine ⟨ε,he,?_⟩
  intro e hmem τ p q hp hq
  obtain ⟨δ,hδ,hsub⟩ := BusemannSide.nested τ hmem
  exact busemann_eq hδ (fun r hr => hw r (hsub hr) p q hp hq)

theorem RationalSteps.compact_stick (h : RationalSteps L) (d : ℝ)
    (K : Set (SpaceTimePoint × SpaceTimePoint)) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ : BusemannSide, ∀ e ∈ σ.interval d ε, ∀ τ : BusemannSide,
      ∀ z ∈ K, busemann L e τ z.1 z.2 = busemann L d σ z.1 z.2 := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  have hp : 0 < |a|+1 := by positivity
  obtain ⟨ε,he,hl⟩ := h.stick d .left hp
  obtain ⟨δ,hδ,hr⟩ := h.stick d .right hp
  refine ⟨_,lt_min he hδ,?_⟩
  intro σ e hu τ z hz
  have hb : inBox (|a|+1) z.1 ∧ inBox (|a|+1) z.2 := by
    rw [inBox_iff,inBox_iff,← max_le_iff,← Prod.norm_def]
    linarith [ha z hz,le_abs_self a]
  cases σ with
  | left => exact hl e (BusemannSide.left.mono (min_le_left _ _) hu) τ _ _ hb.1 hb.2
  | right => exact hr e (BusemannSide.right.mono (min_le_right _ _) hu) τ _ _ hb.1 hb.2

end
end StationaryHorizon
