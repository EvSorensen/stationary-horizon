import StationaryHorizon.SharedPoint

open Set Filter

namespace StationaryHorizon

variable {g : LandscapeField} {d e x y s : ℝ} {σ τ : BusemannSide}

theorem SharedPoint.outer_meets (hc : SharedPoint g x y s d σ e τ) :
    ∃ t > s, signedRay g d σ .right (x,s) t = signedRay g e τ .left (y,s) t := by
  obtain ⟨t,ht,_,hk,he⟩ := hc
  exact ⟨t,ht,he.trans hk.1.1.2⟩

/-- Theorem 7.9. To cross a jump, extend the upper signed direction a
little to the right without changing its horizontal increment. -/
theorem OrderedEvent.sign_equivalence (h : OrderedEvent g) (s d : ℝ) (hxy : x < y) :
    let A := busemann (landscapeValue g) d .left (y,s) (x,s) =
      busemann (landscapeValue g) d .right (y,s) (x,s)
    (A ↔ SharedPoint g x y s d .left d .right) ∧
    (A ↔ ∃ t > s, signedRay g d .left .right (x,s) t = signedRay g d .right .left (y,s) t) := by
  intro A
  have hb : A → ∃ t > s, signedRay g d .left .right (x,s) t =
      signedRay g d .right .left (y,s) t := by
    intro ha
    let z := ((y,s),(x,s))
    obtain ⟨ε,he,hw⟩ := h.steps.compact_stick d {z} isCompact_singleton
    obtain ⟨e,hd,he'⟩ := exists_between (lt_add_of_pos_right d he)
    have hv := hw .right e ⟨hd,he'⟩ .left z rfl
    have hl : SharedPoint g x y s d .left e .left :=
      h.shared_coalescence hxy hd (Eq.trans ha hv.symm)
    obtain ⟨t,ht,ht'⟩ := hl.outer_meets
    refine ⟨t,ht,le_antisymm ?_ ?_⟩
    · exact (h.cross_order d .left hxy ht).trans
        (h.ray_order .left (p := (y,s)) ht (.inr ⟨rfl,rfl,rfl⟩))
    · rw [ht']
      exact h.ray_order .left (p := (y,s)) ht (.inl hd)
  have hc : (∃ t > s, signedRay g d .left .right (x,s) t =
      signedRay g d .right .left (y,s) t) → SharedPoint g x y s d .left d .right := by
    rintro ⟨t,ht,hf⟩
    exact h.outer_meeting hxy (.inr ⟨rfl,rfl,rfl⟩) ht hf
  exact ⟨⟨fun ha => hc (hb ha),fun hs => hs.same_increment h.toBusemannEvent⟩,
    ⟨hb,fun he => (hc he).same_increment h.toBusemannEvent⟩⟩

end StationaryHorizon
