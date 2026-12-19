import StationaryHorizon.EndpointEscape
import StationaryHorizon.GapTails

open Filter Set MeasureTheory PathLaws.DL.Draft

namespace StationaryHorizon

variable {g : LandscapeField} {s t d : ℝ}

theorem BusemannEvent.later_jump (h : BusemannEvent g)
    {p q : SpaceTimePoint} (hd : d ∈ directionJumps g p q) (hp : p.2 < t) (hq : q.2 < t) :
    ∃ x, directionGap g t d x ≠ directionGap g t d 0 := by
  by_contra! hn
  have he (z : ℝ) : busemann (landscapeValue g) d .left (z,t) (0,t) =
      busemann (landscapeValue g) d .right (z,t) (0,t) := by
    have hz := hn z
    unfold directionGap at hz
    linarith only [hz,h.add d .left (0,t) (0,t) (0,t),h.add d .right (0,t) (0,t) (0,t)]
  have he' (r : SpaceTimePoint) (hr : r.2 < t) :
      busemann (landscapeValue g) d .left r (0,t) =
      busemann (landscapeValue g) d .right r (0,t) := by
    have hw := h.backward d .left hr (0,t)
    simp only [he] at hw
    exact hw.unique (h.backward d .right hr (0,t))
  apply hd
  linarith only [he' p hp,he' q hq,h.add d .left p q (0,t),h.add d .right p q (0,t)]

/-- Transfer both tails from any later time by selecting a left optimizer
for the lower bound and a right optimizer for the upper bound. -/
theorem BusemannEvent.earlier_gap (h : BusemannEvent g)
    (hst : s < t) (hd : DivergentGap g t d) : DivergentGap g s d := by
  let W := fun σ (x : ℝ) => busemann (landscapeValue g) d σ (x,t) (0,t)
  let U := fun σ (x : ℝ) => busemann (landscapeValue g) d σ (x,s) (0,t)
  let L := fun x z => landscapeValue g x s z t
  have hu (σ x z) : L x z + W σ z ≤ U σ x :=
    h.dominates d σ (p := (x,s)) hst (0,t) z
  have hx (σ x) : ∃ z, L x z + W σ z = U σ x :=
    (h.backward d σ (p := (x,s)) hst (0,t)).1
  have he (x : ℝ) : directionGap g s d x = U .right x - U .left x - (U .right 0 - U .left 0) := by
    unfold directionGap U
    linarith only [h.add d .right (x,s) (0,s) (0,t),h.add d .left (x,s) (0,s) (0,t)]
  constructor
  · apply tendsto_atTop.mpr
    intro B
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hd.1.eventually
      (eventually_ge_atTop (B + (U .right 0 - U .left 0))))
    filter_upwards [(h.regular.escape hst _ _ (hu .left 0) a).1] with x ht
    obtain ⟨z,hz⟩ := hx .left x
    have haz := ht z fun y => (hu .left x y).trans_eq hz.symm
    have hi : B + (U .right 0 - U .left 0) ≤ W .right z - W .left z := ha z haz.le
    rw [he]
    linarith only [hi,hz,hu .right x z]
  · apply tendsto_atBot.mpr
    intro B
    obtain ⟨a,ha⟩ := eventually_atBot.mp (hd.2.eventually
      (eventually_le_atBot (B + (U .right 0 - U .left 0))))
    filter_upwards [(h.regular.escape hst _ _ (hu .right 0) a).2] with x ht
    obtain ⟨z,hz⟩ := hx .right x
    have haz := ht z fun y => (hu .right x y).trans_eq hz.symm
    have hi : W .right z - W .left z ≤ B + (U .right 0 - U .left 0) := ha z haz.le
    rw [he]
    linarith only [hi,hz,hu .left x z]

/-- Theorem 5.5(ii), with one event for every time and direction. -/
theorem exceptional_iff_tails {P : ProbabilityMeasure LandscapeField}
    (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ d, Exceptional (landscapeValue g) d ↔ ∀ s, DivergentGap g s d := by
  filter_upwards [busemann_event hp,ae_all_iff.mpr fun n : ℕ => horizontal_gap_tails hp n]
    with g h ha
  intro d
  constructor
  · rintro ⟨p,q,hpq⟩ s
    obtain ⟨n,hn⟩ := exists_nat_gt (max s (max p.2 q.2))
    obtain ⟨hs,hpq'⟩ := max_lt_iff.mp hn
    obtain ⟨hp',hq'⟩ := max_lt_iff.mp hpq'
    exact h.earlier_gap hs (ha n d (h.later_jump hpq hp' hq'))
  · intro hd
    obtain ⟨x,hx⟩ := ((hd 0).1.eventually (eventually_gt_atTop (directionGap g 0 d 0))).exists
    exact ⟨(x,0),(0,0),(h.jump_iff 0 x 0).mpr hx.ne⟩

end StationaryHorizon
