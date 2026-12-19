import StationaryHorizon.TrimCost
import StationaryHorizon.HorizontalJumps

open PathLaws PathLaws.DL.Draft PathLaws.Queues MeasureTheory Filter Set
open scoped ENNReal Topology

namespace StationaryHorizon

variable {g : LandscapeField} {G : LandscapeField → ℝ → PinnedPath}
    {t M a b d δ x y u v : ℝ}

/-- Detect a single jump of the Busemann process by sampling sufficiently
nearby directions on both sides. -/
theorem HorizontalVersion.detect (hv : HorizontalVersion g t (G g)) (h : BusemannEvent g)
    (d x y : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r s, d-ε < r → r < d → d ≤ s → s < d+ε →
      directionIncrement G x y g s - directionIncrement G x y g r =
        directionGap g t d y - directionGap g t d x := by
  obtain ⟨ε,hε,hw⟩ := h.steps.compact_stick d {((y,t),(x,t))} isCompact_singleton
  refine ⟨ε,hε,fun r s hr hrd hds hs => ?_⟩
  have he : busemann (landscapeValue g) s .right (y,t) (x,t) =
      busemann (landscapeValue g) d .right (y,t) (x,t) := by
    rcases hds.eq_or_lt with rfl|hlt
    · rfl
    exact hw .right s ⟨hlt,hs⟩ .right ((y,t),(x,t)) rfl
  have hl := hw .left r ⟨hr,hrd⟩ .right ((y,t),(x,t)) rfl
  unfold directionIncrement directionGap
  rw [← (hv.increment h x y s).1, ← (hv.increment h x y r).1,he,hl]
  linarith only [h.add d .right (y,t) (x,t) (0,t),h.add d .left (y,t) (x,t) (0,t)]

/-- If the total gap is below the cap, cutting off a piece of a spatial
interval costs at least the gap on that piece. -/
theorem HorizontalVersion.gain (hv : HorizontalVersion g t (G g)) (h : BusemannEvent g)
    (ho : ∀ r s : ℝ, r ≤ s → ∀ p q : ℝ, p ≤ q →
      G g r q - G g r p ≤ G g s q - G g s p)
    (hx : x ≤ u) (hu : u ≤ v) (hy : v ≤ y)
    (hM : 0 ≤ M) (had : a < d) (hdb : d ≤ b) (hδ : 0 ≤ δ)
    (hw : directionGap g t d v - directionGap g t d u + δ ≤
      directionGap g t d y - directionGap g t d x)
    (hc : directionGap g t d y - directionGap g t d x ≤ M) :
    jumpCost G M a b u v g + ENNReal.ofReal δ ≤ jumpCost G M a b x y g := by
  obtain ⟨ε,he,hl⟩ := hv.detect (G := G) h d x y
  obtain ⟨η,hη,hr⟩ := hv.detect (G := G) h d u v
  refine cappedMass_witness (fun r s hrs => ho r s hrs u v hu)
    (nested_increment_mono ho hx hy) hM had hdb (lt_min he hη) hδ ?_
  intro r s h₁ h₂ h₃ h₄
  have hm := min_le_left ε η
  have hn := min_le_right ε η
  rw [hl r s (by linarith) h₂ h₃ (by linarith),hr r s (by linarith) h₂ h₃ (by linarith)]
  exact ⟨hw,hc⟩

end StationaryHorizon
