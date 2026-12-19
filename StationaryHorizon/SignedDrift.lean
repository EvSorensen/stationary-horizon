import StationaryHorizon.LineDrift
import StationaryHorizon.Calibration
import StationaryHorizon.Sublinear

open Filter Set MeasureTheory PathLaws.DL.Draft
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {P : ProbabilityMeasure LandscapeField} {s t u : ℝ}

private theorem vertical (h : BusemannEvent g) (hst : s < t) (d : ℝ) (σ : BusemannSide)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x, busemann (landscapeValue g) d σ (x,t) (0,t) ≤
      busemann (landscapeValue g) d σ (x,s) (0,s) + C + ε*|x| := by
  obtain ⟨_,hc⟩ := h.regular.bound
  have hd := sub_pos.mpr hst
  obtain ⟨A,_,ha⟩ := hc.sublinear (s := s) hd hd (show 0 < ε/2 by positivity)
  refine ⟨A + busemann (landscapeValue g) d σ (0,s) (0,t),fun x => ?_⟩
  have hl := (abs_le.mp (ha x x t le_rfl le_rfl)).1
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hl
  have hu := h.dominates d σ (p := (x,s)) hst (0,t) x
  dsimp only at hu
  linarith only [hl,hu,h.add d σ (x,s) (0,s) (0,t)]

/-- Interpolate between integer times by comparing along vertical
segments. Their landscape weights have sublinear spatial error. -/
theorem BusemannEvent.between_drift (h : BusemannEvent g) (hst : s < t) (htu : t < u)
    (d : ℝ) (σ : BusemannSide)
    (hs : LineDrift (fun x => busemann (landscapeValue g) d σ (x,s) (0,s)) d)
    (hu : LineDrift (fun x => busemann (landscapeValue g) d σ (x,u) (0,u)) d) :
    LineDrift (fun x => busemann (landscapeValue g) d σ (x,t) (0,t)) d := by
  intro ε he
  have hp := half_pos he
  obtain ⟨A,ha⟩ := hs _ hp
  obtain ⟨B,hb⟩ := hu _ hp
  obtain ⟨C,hc⟩ := vertical h hst d σ hp
  obtain ⟨D,hd⟩ := vertical h htu d σ hp
  refine ⟨max (A+C) (B+D),fun x => abs_le.mpr ?_⟩
  constructor
  · linarith only [(abs_le.mp (hb x)).1,hd x,le_max_right (A+C) (B+D)]
  · linarith only [(abs_le.mp (ha x)).2,hc x,le_max_left (A+C) (B+D)]

/-- Lemma 5.12(iv), both spatial limits on one event. -/
theorem signed_drift (hp : IsDirectedLandscapeLaw P) :
    ∀ᵐ g ∂P.toMeasure, ∀ (d : ℝ) (σ : BusemannSide) (t : ℝ),
      let f := fun x : ℝ => busemann (landscapeValue g) d σ (x,t) (0,t) / x
      Tendsto f atTop (𝓝 (2*d)) ∧ Tendsto f atBot (𝓝 (2*d)) := by
  filter_upwards [busemann_event hp,ae_all_iff.mpr fun n : ℤ =>
    ae_all_iff.mpr fun q : ℚ => line_drift_ae hp n q] with g h hr
  intro d σ t
  obtain ⟨n,hn⟩ := exists_int_lt t
  obtain ⟨m,hm⟩ := exists_int_gt t
  have hs := h.between_drift hn hm d σ (h.interpolate_drift n (hr n) d σ)
    (h.interpolate_drift m (hr m) d σ)
  exact ⟨hs.limit (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id),
    hs.limit (tendsto_atTop_mono (fun x : ℝ => neg_le_abs x) tendsto_neg_atBot_atTop)⟩

end StationaryHorizon
