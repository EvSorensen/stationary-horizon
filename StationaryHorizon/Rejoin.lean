import StationaryHorizon.CompactCoalescence

open Set Filter
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {p q : SpaceTimePoint} {f k : ℝ → ℝ}
    {d s t u : ℝ} {σ : BusemannSide}

theorem CalibratedRay.restart (hf : CalibratedRay g d σ p f) (hs : p.2 ≤ s) :
    CalibratedRay g d σ (f s,s) f := ⟨rfl,fun _ _ hv hw => hf.2 (hs.trans hv) hw⟩

/-- A meeting preceded by even one separation is permanent. -/
theorem OrderedEvent.rejoin (h : OrderedEvent g)
    (hf : CalibratedRay g d σ p f) (hk : CalibratedRay g d σ q k)
    (hp : p.2 ≤ s) (hq : q.2 ≤ s) (hne : f s ≠ k s) (hst : s < t)
    (he : f t = k t) : EqOn f k (Ici t) := by
  intro u hu
  rcases (show t ≤ u from hu).eq_or_lt with rfl|hu
  · exact he
  rcases hne.lt_or_gt with hl|hl
  · exact (h.meeting (hf.restart hp) (hk.restart hq) hl hst).2 he u hu
  exact ((h.meeting (hk.restart hq) (hf.restart hp) hl hst).2 he.symm u hu).symm

/-- Theorem 7.1(i). If the first common point is strictly after the
later start, it is the coalescence point. -/
theorem OrderedEvent.first_common (h : OrderedEvent g)
    (hf : CalibratedRay g d σ p f) (hk : CalibratedRay g d σ q k) :
    ∃ t, IsLeast {u | max p.2 q.2 ≤ u ∧ f u = k u} t ∧
      (max p.2 q.2 < t → EqOn f k (Ici t)) := by
  obtain ⟨T,hp,hq,he⟩ := h.coalescence hf hk
  have ht := (max_lt hp hq).le
  have ha : p.2 ≤ max p.2 q.2 := le_max_left _ _
  have hb : q.2 ≤ max p.2 q.2 := le_max_right _ _
  obtain ⟨t,hmin⟩ := first_intersection
    ((hf.continuous h.toBusemannEvent).mono (Ici_subset_Ici.mpr ha))
    ((hk.continuous h.toBusemannEvent).mono (Ici_subset_Ici.mpr hb))
    ⟨T,ht,he (show T ∈ Ici T from le_refl T)⟩
  refine ⟨t,hmin,fun ht' => h.rejoin hf hk ha hb ?_ ht' hmin.1.2⟩
  exact fun he' => ht'.not_ge (hmin.2 (show max p.2 q.2 ∈
    {u | max p.2 q.2 ≤ u ∧ f u = k u} from ⟨le_rfl,he'⟩))

end StationaryHorizon
