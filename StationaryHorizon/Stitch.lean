import StationaryHorizon.SegmentDeficit

open Set

namespace StationaryHorizon

variable {g : LandscapeField} {f k : ℝ → ℝ} {I : Set ℝ} {a b c : ℝ}

theorem GeodesicOn.congr (hf : GeodesicOn g f I) (he : EqOn k f I) :
    GeodesicOn g k I := by
  refine ⟨hf.1.congr he,?_⟩
  intro x y z hx hy hz hxy hyz
  simp only [leg,he hx,he hy,he hz]
  exact hf.2 hx hy hz hxy hyz

/-- Equality across one cut propagates to all subintervals by the
reverse triangle inequality. Degenerate end pieces are allowed. -/
theorem GeodesicOn.stitch (hl : GeodesicOn g f (Icc a b)) (hr : GeodesicOn g f (Icc b c))
    (h : BusemannEvent g) (hab : a ≤ b) (hbc : b ≤ c)
    (he : a < b → b < c → leg g f a b + leg g f b c = leg g f a c) :
    GeodesicOn g f (Icc a c) := by
  have tri {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
      leg g f x y + leg g f y z ≤ leg g f x z :=
    h.regular.metric.triangle hxy hyz _ _ _
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hb' := left_mem_Icc.mpr hbc
  have hc := right_mem_Icc.mpr hbc
  have cross {x z : ℝ} (hx : a ≤ x) (hxb : x < b) (hbz : b < z) (hz : z ≤ c) :
      leg g f x b + leg g f b z = leg g f x z := by
    have step : leg g f x b + leg g f b c = leg g f x c := by
      have h₀ := he (hx.trans_lt hxb) (hbz.trans_le hz)
      rcases hx.eq_or_lt with rfl|hax
      · exact h₀
      linarith only [h₀,tri hax (hxb.trans (hbz.trans_le hz)),tri hxb (hbz.trans_le hz),
        hl.2 ha ⟨hax.le,hxb.le⟩ hb hax hxb]
    rcases hz.eq_or_lt with rfl|hzc
    · exact step
    linarith only [step,tri (hxb.trans hbz) hzc,tri hxb hbz,
      hr.2 hb' ⟨hbz.le,hzc.le⟩ hc hbz hzc]
  constructor
  · have hu := hl.1.union_of_isClosed hr.1 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hab hbc] at hu
  intro x y z hx hy hz hxy hyz
  rcases le_or_gt z b with hz'|hz'
  · exact hl.2 ⟨hx.1,(hxy.trans hyz).le.trans hz'⟩ ⟨hy.1,hyz.le.trans hz'⟩
      ⟨hz.1,hz'⟩ hxy hyz
  rcases le_or_gt b x with hx'|hx'
  · exact hr.2 ⟨hx',hx.2⟩ ⟨hx'.trans hxy.le,hy.2⟩
      ⟨hx'.trans (hxy.trans hyz).le,hz.2⟩ hxy hyz
  have hw := cross hx.1 hx' hz' hz.2
  rcases lt_trichotomy y b with hy'|rfl|hy'
  · linarith only [hw,cross hy.1 hy' hz' hz.2,
      hl.2 ⟨hx.1,hx'.le⟩ ⟨hy.1,hy'.le⟩ hb hxy hy']
  · exact hw
  · linarith only [hw,cross hx.1 hx' hy' hy.2,
      hr.2 hb' ⟨hy'.le,hy.2⟩ ⟨hz'.le,hz.2⟩ hy' hyz]

end StationaryHorizon
