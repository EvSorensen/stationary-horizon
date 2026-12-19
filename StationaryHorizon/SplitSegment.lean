import StationaryHorizon.LastCommon
import StationaryHorizon.BracketDirection
import StationaryHorizon.SeamOrder

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {p : SpaceTimePoint} {S : BusemannSide}
    {f : ℝ → ℝ} {u d : ℝ}

def ExtremeSegment (g : LandscapeField) (p : SpaceTimePoint) (S : BusemannSide)
    (f : ℝ → ℝ) (u : ℝ) :=
  f p.2 = p.1 ∧ ∀ t ∈ Ioo p.2 u, Extreme S (seamSet g p (f u,u) t) (f t)

theorem BusemannEvent.bracket_segment (h : BusemannEvent g)
    (hf : ExtremeSegment g p S f u)
    (hb : Brackets S (signedRay g d .left S p u) (f u) (signedRay g d .right S p u))
    (t : ℝ) (ht : t ∈ Ico p.2 u) :
    signedRay g d .left S p t ≤ f t ∧ f t ≤ signedRay g d .right S p t := by
  rcases ht.1.eq_or_lt with rfl|hs
  · rw [signedRay_start,signedRay_start,hf.1]
    exact ⟨le_rfl,le_rfl⟩
  have hl := (h.consistent d .left S (p := p) hs ht.2).1
  have hr := (h.consistent d .right S (p := p) hs ht.2).1
  have hm := hf.2 t ⟨hs,ht.2⟩
  cases S with
  | left =>
    rw [Brackets] at hb
    exact ⟨h.regular.seam_order (S := .left) hs ht.2 hb.1 hl hm.1,
      h.regular.seam_order (S := .left) hs ht.2 hb.2.le hm hr.1⟩
  | right =>
    rw [Brackets] at hb
    exact ⟨h.regular.seam_order (S := .right) hs ht.2 hb.1.le hm hl.1,
      h.regular.seam_order (S := .right) hs ht.2 hb.2 hr hm.1⟩

theorem EscapeEvent.split_segment (h : EscapeEvent g) (hu : p.2 < u)
    (hf : ExtremeSegment g p S f u) :
    ∃! d, Brackets S (signedRay g d .left S p u) (f u) (signedRay g d .right S p u) ∧
      ∃ t ∈ Ico p.2 u, SideSplit g (f t,t) d S := by
  obtain ⟨d,hd,hw⟩ := h.bracket_direction S hu (f u)
  have hlt : signedRay g d .left S p u < signedRay g d .right S p u := by
    cases S with
    | left => exact hd.1.trans_lt hd.2
    | right => exact hd.1.trans_le hd.2
  obtain ⟨t,ht,he,hs⟩ := h.last_common hu hlt.ne
  have hb := h.bracket_segment hf hd t ht
  have eq := le_antisymm hb.1 (hb.2.trans_eq he.symm)
  exact ⟨d,⟨hd,t,ht,by rwa [← eq]⟩,fun e hh => hw e hh.1⟩

end StationaryHorizon
