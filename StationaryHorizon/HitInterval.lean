import StationaryHorizon.DirectionJumps

open Filter Set

namespace StationaryHorizon

variable {g : LandscapeField} {x y a b : ℝ}

private theorem no_jump_inside (h : BusemannEvent g) (t : ℝ) (hxy : x ≤ y)
    (he : busemann (landscapeValue g) a .right (y,t) (x,t) =
      busemann (landscapeValue g) b .right (y,t) (x,t)) {d : ℝ} (hd : d ∈ Ioo a b) :
    d ∉ directionJumps g (y,t) (x,t) := by
  have hl := h.compare (σ := .right) (τ := .left) (Or.inl hd.1) hxy t
  have hr := h.compare (σ := .right) (τ := .right) (Or.inl hd.2) hxy t
  have hm := h.compare (Or.inr (show d = d ∧ BusemannSide.left = .left ∧
    BusemannSide.right = .right from ⟨rfl,rfl,rfl⟩)) hxy t
  exact fun hn => hn (le_antisymm hm (hr.trans (he.ge.trans hl)))

theorem BusemannEvent.hits (h : BusemannEvent g) (x y t : ℝ)
    (hab : a < b) (ha : ¬ Exceptional (landscapeValue g) a)
    (hb : ¬ Exceptional (landscapeValue g) b) :
    (Ioo a b ∩ directionJumps g (y,t) (x,t)).Nonempty ↔
      busemann (landscapeValue g) a .right (y,t) (x,t) ≠
      busemann (landscapeValue g) b .right (y,t) (x,t) := by
  constructor
  · rintro ⟨d,hd,hd'⟩ he
    rcases le_total x y with hxy|hyx
    · exact no_jump_inside h t hxy he hd hd'
    have rev (c : ℝ) : busemann (landscapeValue g) c .right (x,t) (y,t) =
        -busemann (landscapeValue g) c .right (y,t) (x,t) := by
      linarith only [h.add c .right (x,t) (y,t) (x,t),h.add c .right (x,t) (x,t) (x,t)]
    have hn := no_jump_inside h t hyx (by rw [rev a,rev b,he] :
      busemann (landscapeValue g) a .right (x,t) (y,t) =
      busemann (landscapeValue g) b .right (x,t) (y,t)) hd
    rw [h.jump_iff] at hn hd'
    exact hn (Ne.symm hd')
  · intro hne
    by_contra hn
    have hs : Icc a b ⊆ (directionJumps g (y,t) (x,t))ᶜ := by
      intro d hd hm
      rcases hd.1.eq_or_lt with rfl|hl
      · exact ha ⟨_,_,hm⟩
      rcases hd.2.eq_or_lt with rfl|hr
      · exact hb ⟨_,_,hm⟩
      exact hn ⟨d,⟨hl,hr⟩,hm⟩
    exact hne (h.constant_off_jumps _ _ isPreconnected_Icc hs
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) .right .right)

end StationaryHorizon
