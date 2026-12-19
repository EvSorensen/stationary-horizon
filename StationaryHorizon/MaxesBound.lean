import StationaryHorizon.Calibration
import StationaryHorizon.EarlyTimes

open Filter Set
open scoped Topology

namespace StationaryHorizon

variable {g : LandscapeField} {a : ℝ}

private theorem quadratic_bound {D K B δ z : ℝ} (hD : 0 < D)
    (hh : z^2/D - 2*|z| - K ≤ B + δ) :
    |z| ≤ |(D+1)^2 + D*(K+B+δ)|+1 := by
  have h₃ := (div_le_iff₀ hD).mp (show z^2/D ≤ B + δ + 2*|z| + K by linarith)
  have h₄ := sq_nonneg (|z|-(D+1))
  have h₅ := sq_abs z
  have h₆ := le_abs_self ((D+1)^2 + D*(K+B+δ))
  linarith only [h₃,h₄,h₅,h₆,abs_nonneg z]

private theorem loss_bound {W₁ W₂ W₃ X Y Z R δ B : ℝ}
    (hz : W₃ ≤ Z + δ) (hu : X ≤ W₂) (hl : Y + Z ≤ R)
    (hw : W₁ + W₃ = W₂) (hb : W₁ ≤ B) : X + Y - R ≤ B + δ := by
  linarith only [hz,hu,hl,hw,hb]


private theorem box_upper (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (a : ℝ) (q : SpaceTimePoint) :
    ∃ B : ℝ, ∀ p, inBox a p → busemann (landscapeValue g) d σ q p ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : SpaceTimePoint × SpaceTimePoint) (max ‖q‖ a)
    ).exists_bound_of_continuousOn (h.continuous d σ).continuousOn
  refine ⟨B,fun p hp => ?_⟩
  have hm : (q,p) ∈ Metric.closedBall (0 : SpaceTimePoint × SpaceTimePoint) (max ‖q‖ a) := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max le_rfl (inBox_iff.mp hp)
  have hb : ‖busemann (landscapeValue g) d σ q p‖ ≤ B := hB (q,p) hm
  rw [Real.norm_eq_abs] at hb
  exact (abs_le.mp hb).2

private theorem sandwich (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    {q p r : SpaceTimePoint} {v B δ : ℝ} (h₁ : v < p.2) (h₂ : q.2 < r.2) (hst : p.2 < r.2)
    (hz : busemann (landscapeValue g) d σ p r ≤ landscapeValue g p.1 p.2 r.1 r.2 + δ)
    (hb : busemann (landscapeValue g) d σ q p ≤ B) :
    landscapeValue g q.1 q.2 r.1 r.2 + landscapeValue g 0 v p.1 p.2 -
      landscapeValue g 0 v r.1 r.2 ≤ B + δ :=
  loss_bound hz (h.weight_le d σ (p := q) (q := r) h₂)
    (h.regular.metric.triangle h₁ hst 0 p.1 r.1) (h.add d σ q p r) hb

/-- Theorem 5.9(i). Compare the cocycle at a point earlier than the
whole box with the landscape from a second, nearer point. This keeps
both parabolic estimates away from the time diagonal. -/
theorem BusemannEvent.near_maxes_bound (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    (ha : 0 ≤ a) (δ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : SpaceTimePoint) (t z : ℝ), inBox a p → |t| ≤ a →
      p.2 < t → busemann (landscapeValue g) d σ p (z,t) ≤
        landscapeValue g p.1 p.2 z t + δ → |z| ≤ M := by
  obtain ⟨C,hc⟩ := h.regular.bound
  obtain ⟨K,hK⟩ := hc.early_times ha
  let q : SpaceTimePoint := (0,-(5*a+2))
  obtain ⟨B,hB⟩ := box_upper h d σ a q
  let D := 2*(2*a+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨|(D+1)^2 + D*(K+B+δ)|+1,by positivity,?_⟩
  intro p t z hp hta hst hz
  have h₁ : -(a+1) < p.2 := by linarith only [(abs_le.mp hp.2).1]
  have h₂ : -(5*a+2) < t := by linarith only [ha,(abs_le.mp hta).1]
  apply quadratic_bound (B := B) (δ := δ) (K := K) hD
  exact (hK p.1 p.2 z t hp.1 hp.2 hta).trans
    (sandwich h d σ (q := q) (p := p) (r := (z,t)) h₁ h₂ hst hz (hB p hp))

theorem BusemannEvent.maxes_bound (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide) (ha : 0 ≤ a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : SpaceTimePoint) (t z : ℝ), inBox a p → |t| ≤ a →
      p.2 < t → z ∈ signedMaxes g d σ p t → |z| ≤ M := by
  obtain ⟨M,hM,hm⟩ := h.near_maxes_bound d σ ha 0
  refine ⟨M,hM,fun p t z hp ht hpt hz => hm p t z hp ht hpt ?_⟩
  rw [add_zero]
  exact ((h.maxes_iff hpt).mp hz).ge

/-- Lemma 5.13, for an arbitrary reference point in the cocycle. -/
theorem BusemannEvent.score_tails (h : BusemannEvent g) (d : ℝ) (σ : BusemannSide)
    {p : SpaceTimePoint} {t : ℝ} (hpt : p.2 < t) (q : SpaceTimePoint) :
    Tendsto (fun z => landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) q)
      (cocompact ℝ) atBot := by
  apply tendsto_atBot.mpr
  intro B
  obtain ⟨M,hM,hm⟩ := h.near_maxes_bound d σ (show 0 ≤ ‖p‖+|t| by positivity)
    (busemann (landscapeValue g) d σ p q - B)
  apply mem_cocompact.mpr
  refine ⟨Icc (-M) M,isCompact_Icc,?_⟩
  intro z hz
  change landscapeValue g p.1 p.2 z t + busemann (landscapeValue g) d σ (z,t) q ≤ B
  by_contra! he
  apply hz
  apply abs_le.mp
  exact hm p t z (inBox_iff.mpr (le_add_of_nonneg_right (abs_nonneg t)))
    (le_add_of_nonneg_left (norm_nonneg p)) hpt (by linarith only [he,h.add d σ p (z,t) q])

end StationaryHorizon
